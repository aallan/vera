"""Vera WASM translation layer — AST to WAT bridge.

Translates Vera AST expressions into WebAssembly Text format (WAT)
instructions for compilation to WASM binary.  Manages slot environments,
local variable allocation, string pool, and instruction generation.

The ``WasmContext`` class is composed from several mixin modules that
each handle a specific concern:

* :mod:`~vera.wasm.inference` — type inference and utility methods
* :mod:`~vera.wasm.operators` — binary/unary operators, control flow,
  quantifiers, assert/assume, old/new
* :mod:`~vera.wasm.calls` — function calls, generic resolution, handle
* :mod:`~vera.wasm.closures` — closures and free variable analysis
* :mod:`~vera.wasm.data` — constructors, match, arrays, indexing

See spec/11-compilation.md for the compilation specification.
"""

from __future__ import annotations

import itertools
import re
from collections.abc import Iterator, Mapping
from collections.abc import Set as AbstractSet
from contextlib import contextmanager
from typing import TYPE_CHECKING, Any, Callable, NoReturn

from vera import ast, fold
from vera.naming import EMPTY_ALIAS_ENV, AliasEnv
from vera.obligations.table import BODY, Evaluation, ObligationTable, Row
from vera.skip import (
    DERIVED_HELPER_DEPTH_CAP,
    CodegenInvariantError,
    CodegenSkip,
)
from vera.slots import bare_call_denotes_user_fn
from vera.tail_position import self_tail_calls
from vera.trap_registry import (
    CHECK_MARKER_RE,
    TRAP_EMITTERS,
    TRAP_KINDS,
    check_marker,
    signal_instructions,
)

if TYPE_CHECKING:
    from vera.codegen import ConstructorLayout
    from vera.typed import Instance, TypedProgram

from vera.wasm.helpers import (  # noqa: F401 — re-exported for consumers
    _INLINE_I32_TYPES,
    CellNames,
    StateClauseEntry,
    StringPool,
    WasmSlotEnv,
    bind_slot_value_from_stack,
    contains_shadow_push,
    gc_shadow_push,
    is_gc_pointer_base,
    wasm_type,
)
from vera.wasm.inference import InferenceMixin
from vera.wasm.operators import OperatorsMixin
from vera.wasm.calls import CallsMixin
from vera.wasm.calls_arrays import CallsArraysMixin
from vera.wasm.calls_containers import CallsContainersMixin
from vera.wasm.calls_encoding import CallsEncodingMixin
from vera.wasm.calls_handlers import CallsHandlersMixin
from vera.wasm.calls_markup import CallsMarkupMixin
from vera.wasm.calls_math import CallsMathMixin
from vera.wasm.calls_parsing import CallsParsingMixin
from vera.wasm.calls_strings import CallsStringsMixin
from vera.wasm.closures import ClosuresMixin
from vera.wasm.coercion import CoercionMixin
from vera.wasm.data import DataMixin


# =====================================================================
# WASM translation context
# =====================================================================


#: Identities for per-module record entries (#1479).  Unique across the
#: process, so an entry can never be mistaken for one from another module:
#: the record is read back from each module's own text by these numbers.
_CHECK_IDS = itertools.count(1)

#: The per-module record while a module is compiled: entry id -> (the
#: `TRAP_EMITTERS` key, the node the check's span comes from, its path
#: within that node's value (:attr:`vera.trap_registry.EmittedCheck.path`),
#: and the obligation table row it is the runtime half of (#1695, by id).
CheckRecord = dict[int, tuple[str, ast.Node | None, tuple[str, ...], int | None]]


class WasmContext(
    InferenceMixin,
    OperatorsMixin,
    CallsMixin,
    CallsArraysMixin,
    CallsContainersMixin,
    CallsEncodingMixin,
    CallsHandlersMixin,
    CallsMarkupMixin,
    CallsMathMixin,
    CallsParsingMixin,
    CallsStringsMixin,
    ClosuresMixin,
    CoercionMixin,
    DataMixin,
):
    """Generates WAT instructions for a single function body.

    Manages local variable allocation and dispatches expression
    translation.  Mirrors SmtContext in smt.py.

    Composed from five mixin classes, each in its own module.
    This class provides __init__, configuration setters, local
    allocation, the expression dispatcher (translate_expr), and
    block translation (translate_block).
    """

    def __init__(
        self,
        string_pool: StringPool,
        effect_ops: dict[str, tuple[str, bool]] | None = None,
        effect_op_cells: dict[str, CellNames] | None = None,
        state_getters: dict[str, str] | None = None,
        ctor_layouts: dict[str, ConstructorLayout] | None = None,
        adt_ctor_layouts: (
            dict[str, dict[str, ConstructorLayout]] | None
        ) = None,
        adt_type_names: set[str] | None = None,
        generic_fn_info: (
            dict[str, tuple[tuple[str, ...], tuple[ast.TypeExpr, ...]]] | None
        ) = None,
        ctor_to_adt: dict[str, str] | None = None,
        known_fns: set[str] | None = None,
        scoped_fns: set[str] | None = None,
        ctor_adt_tp_indices: dict[str, tuple[int | None, ...]] | None = None,
        adt_tp_counts: dict[str, int] | None = None,
        adt_tp_param_names: dict[str, tuple[str, ...]] | None = None,
        checks: CheckRecord | None = None,
        value_data_types: frozenset[str] | None = None,
        adt_ctor_tp_indices: (
            dict[str, dict[str, tuple[int | None, ...]]] | None) = None,
        fn_display_names: Mapping[str, str] | None = None,
        obligations: ObligationTable | None = None,
    ) -> None:
        self.string_pool = string_pool
        # #1695: the typed program's obligation table, the one source of
        # every guard this context emits: a site asks for its row
        # (`_row`) and emits iff the row is guardable; a check at a node
        # the table lists no row for is a `CodegenInvariantError`
        # (`_record_check`).  `_evaluation` names the evaluation the rows
        # read are of: the body's, or a measure's or a predicate's lowering
        # in progress (`_evaluating`).
        self._obligations: ObligationTable | None = obligations
        self._evaluation: Evaluation = BODY
        # #1694: each module declaration's link name to the name a message
        # shows for it (`vera.binding.display_names`), which every site
        # message `_emit_trap` interns is spelled through.
        self._fn_display_names: Mapping[str, str] = fn_display_names or {}
        self._next_local: int = 0
        self._locals: list[tuple[str, str]] = []  # (name, wat_type)
        self._result_local: int | None = None
        # Effect operation mapping: op_name -> (wasm_call_target, is_void)
        # e.g. {"get": ("$vera.state_get_Int", False),
        #        "put": ("$vera.state_put_Int", True)}
        self._effect_ops = effect_ops or {}
        # #1218: op_name -> the CELL that op dispatches to, as the canonical
        # pair :class:`CellNames` (identity + representation).  The registry
        # in lock-step with `_effect_ops`, populated at the same two injection
        # sites and saved/restored the same way.  It exists so a call site
        # can ask "which cell is this?" from the canonical side: the answers
        # used to be recovered by slicing the mangled family back out of the
        # op's own `$vera.state_put_…` dispatch target, which is a SECOND
        # derivation of the family — and re-mangling an already-mangled name
        # is the exact non-idempotence trap #1233's round-5 review found.
        # Only State get/put have entries; `throw` and user-effect ops reach
        # no host cell and are absent.
        self._effect_op_cells: dict[str, CellNames] = effect_op_cells or {}
        # #1285: cell FAMILY -> that cell's `$vera.state_get_<T>` import.
        # The registries above are keyed by op NAME, which is the right
        # key for a call site (`get(())` names no family, so it means
        # whichever cell the row or the enclosing handler binds) and the
        # wrong key for a contract: `new(State<Bool>)` names its family
        # explicitly, exactly as `old(State<Bool>)` does.  Reading the
        # name-keyed registry gave `new()` whichever family's getter was
        # installed LAST, so under `effects(<State<Int>, State<Bool>>)` a
        # `new(State<Bool>)` read `state_get_Int` — an i64 into the Bool
        # comparison's `i32.eq`, check-green and verify-green, dead at load.
        # Keyed and populated so `new()` resolves the way `old()` already
        # did (`_state_effect_family` on both sides), and NOT filtered by
        # bare-call ownership (#1284): a contract form names the effect, so
        # a user `fn get` cannot shadow it.
        self._state_getters: dict[str, str] = state_getters or {}
        # #976 option C: op_name -> :class:`StateClauseEntry` for the
        # innermost enclosing ``handle[State<T>]``.  When a get/put call site
        # has an entry here, the clause BODY is inlined at the site
        # (intrinsic-hybrid semantics: intrinsic store/read, clause executes,
        # ``resume(v)`` is the op's result, ``with`` overrides the store).
        # Empty for a declared-``effects(<State<T>>)`` function with no
        # handler — those keep the bare host-cell call.  Saved/restored
        # around each handler body exactly like ``_effect_ops`` (nested
        # handlers).  The entry carries the handler-DECLARATION scope the
        # clause compiles in: see :class:`StateClauseEntry`.
        self._state_clause_ops: dict[str, StateClauseEntry] = {}
        # True while translating an inlined State clause body/`with` expr —
        # gates the ``resume(v)`` lowering (v IS the op's result value).
        self._in_state_clause: bool = False
        # The active clause's cell REPRESENTATION name while translating
        # it — lets the resume lowering apply the #865 Byte-literal width
        # coercion (`resume(0)` in a `State<Byte>` get clause is the
        # op's i32 result).  The BASE rather than the family (#1218): a
        # refined `Byte` cell has its own family and the same i32 width.
        self._state_clause_family_base: str | None = None
        # #1233: the host cell stack, as FAMILIES, at the current emission
        # point — one entry per enclosing `handle[State<T>]` whose
        # `state_push_T` has run, innermost last.  Maintained by
        # `_translate_handle_state` around its handled body.
        self._pushed_cell_families: list[str] = []
        # The index into `_pushed_cell_families` from which the cells are
        # SHADOWS of the scope the current op registries belong to.  Equal to
        # `len(_pushed_cell_families)` inside a handled body (an op there
        # reaches the innermost cell, which is its own handler's); rolled back
        # to the handler's DECLARATION-time value while an inlined clause body
        # is translated, because a bare op there resolves into that
        # declaration scope (#1211) while the intrinsics still address the
        # innermost cell of the family.  A family occurring in
        # `_pushed_cell_families[_addressable_from:]` is therefore
        # unreachable — refused loudly rather than compiled to hybrid
        # semantics (see `_reject_unaddressable_clause_op`).
        self._addressable_from: int = 0
        # #1211: how many clause bodies are being inlined into one another
        # right now.  Each outward re-entry re-expands another clause, so the
        # emitted code is exponential in this depth — bounded by
        # `STATE_CLAUSE_INLINE_DEPTH_CAP`.
        self._clause_inline_depth: int = 0
        # Constructor layout mapping: ctor_name -> ConstructorLayout
        self._ctor_layouts: dict[str, ConstructorLayout] = ctor_layouts or {}
        # #1414: the same layouts keyed per OWNING ADT, because the flat map
        # above cannot represent two data types sharing a constructor name —
        # it is built by `update()` across every ADT, so the last declaration
        # registered wins the slot outright.  §8.4.1 makes the prelude's data
        # types shadowable, so that collision is a legal program: a user
        # `data ZzBox { Less(Bool) }` was measured making EVERY `Ordering` in
        # the program render as `Less(false)`, check-clean and verify-clean.
        # A site that knows which ADT it means reads this map; one that has
        # only a bare constructor name (an ordinary `Some(x)` call, which the
        # checker has already resolved) keeps the flat one.
        self._adt_ctor_layouts: dict[str, dict[str, ConstructorLayout]] = (
            adt_ctor_layouts or {}
        )
        # ADT type names for slot/param type resolution
        self._adt_type_names: set[str] = adt_type_names or set()
        # #1534: the data types a VALUE's type can name whatever this
        # namespace can name -- every user declaration's layout key, which
        # has one owner after the #1317 renames, less the names a built-in
        # also answers to.  Read only through `_value_adt_key`.
        self._value_data_types: frozenset[str] = (
            value_data_types or frozenset())
        # #1534: the per-OWNER constructor type-parameter indices, the twin
        # of `_adt_ctor_layouts` -- the LIVE nested map.  The by-name
        # `_ctor_adt_tp_indices` is this namespace's projection, so it
        # answers for a same-named constructor of another type.
        self._adt_owned_tp_indices: dict[
            str, dict[str, tuple[int | None, ...]]] = (
            adt_ctor_tp_indices or {})
        # Generic function info for call rewriting:
        # fn_name -> (forall_vars, param_type_exprs)
        self._generic_fn_info: dict[
            str, tuple[tuple[str, ...], tuple[ast.TypeExpr, ...]]
        ] = generic_fn_info or {}
        # Constructor name → ADT name reverse mapping
        self._ctor_to_adt: dict[str, str] = ctor_to_adt or {}
        # Every WASM symbol this compilation registered — the REGISTRATION
        # question, and only that: `_translate_call`'s guard rail asks whether
        # a RESOLVED call target (already mono-mangled, already `mod$…`
        # rerouted) has an implementation to land on.  Flat by nature; a
        # symbol emitted for some other namespace is still a symbol.
        self._known_fns: set[str] = known_fns or set()
        # The names visible in the compiling declaration's LEXICAL scope —
        # #1284's ownership question, which is a different one (#1299).
        # Splitting them is the fix: one table answers "does this symbol
        # exist?", the other "whose declaration does this bare name denote
        # HERE?", and answering the second with the first is what let an
        # invisible import claim a call site's `get`.  Defaults to
        # ``known_fns`` so a context built without one keeps the flat
        # answer rather than silently owning NO name — an empty scope would
        # route every bare call to the op registries, which is the opposite
        # error and a far louder one.
        # Stack shapes recorded by a lowering that installs its own
        # scope, keyed by expression id (#1371).  See `_stack_shape_of`.
        self._scoped_expr_shape: dict[int, str] = {}
        self._scoped_fns: set[str] = (
            self._known_fns if scoped_fns is None else scoped_fns
        )
        # Per-field ADT type-param indices for sparse constructors (e.g. Err → (1,))
        self._ctor_adt_tp_indices: dict[str, tuple[int | None, ...]] = (
            ctor_adt_tp_indices or {}
        )
        # Maps ADT name → number of type parameters
        self._adt_tp_counts: dict[str, int] = adt_tp_counts or {}
        # #773: ADT name → ordered type-parameter NAMES, for structural-Eq
        # substitution inside parameterized field types (`List<T>` → `List<Int>`)
        self._adt_tp_param_names: dict[str, tuple[str, ...]] = (
            adt_tp_param_names or {}
        )
        # #735: the host imports the emitted calls use, by import name (a
        # row's, or an instance's: `map_insert$ks_vi`), each emitter adding
        # the ones it calls, propagated to codegen core, which declares them
        # from the registry's rows.
        self._host_imports_used: set[str] = set()
        # #1744: the State cells and Exn tags the emitted code uses, by the
        # family their calls are named by, with the type expression each was
        # written at, in the order of first use.  Each emitter of a cell's
        # call (a handler's push, put and pop, a `get` or `put`, an inlined
        # clause, an `old` snapshot, a `new` read) and of a tag's use (a
        # `throw`, a handler's `catch`) adds its own; codegen core declares
        # them at the same merges as the host imports, so a function
        # dropped before its merge declares none.
        self._cells_used: dict[str, ast.TypeExpr] = {}
        self._tags_used: dict[str, ast.TypeExpr] = {}
        # #573: wrap-table flag — set when any host-handle type
        # migrates to the heap-wrap-as-ADT scheme so the GC
        # sweep can reclaim host-side store entries.  Currently
        # set by Map operations (phase 1 of #573).  Set / Decimal
        # / JSON / HTML migrations track this same flag in
        # follow-ups.  When true, `assembly.py` allocates a
        # 64 KiB wrap-table region in linear memory, emits the
        # `$register_wrapper` helper, and adds a Phase-2c walk
        # to `$gc_collect` that fires `host_decref_handle` for
        # unmarked wrappers.
        self._needs_wrap_table: bool = False
        # #1479: set by `_emit_trap` beside every `vera.trap` call it emits
        # — the one signal every named check raises, its kind a code rather
        # than an import of its own — so assembly declares the import.
        # Merged into the CodeGenerator at every per-scope seam (the function
        # body after its postconditions in functions.py, each lifted closure
        # in closures.py): a seam that drops it leaves a module calling an
        # undeclared `$vera.trap`, which fails to instantiate only on the
        # shape that reaches that scope — the #808 / #823 failure mode.
        self._needs_trap: bool = False
        # #1479: the contract channel's twin, raised the same way by the
        # contract checks `_emit_trap` emits and merged at the same seams.
        self._needs_contract_fail: bool = False
        # #1479: every check this context emitted, by record entry id.
        # Shared with the CodeGenerator (and every other context compiling
        # the same module), which reads the record back from the assembled
        # module text through the marker each entry's instruction carries —
        # so an entry whose instructions never reach the module drops out on
        # its own, and nothing has to be merged or rolled back.
        self._emitted_checks: CheckRecord = checks if checks is not None else {}
        # #1482: the source node a desugared rendering stands for — the
        # `show(...)` call a `float_to_string` call or a structural render was
        # built for, the interpolated part a `to_string`-family call wraps.
        # The verifier locates a rendering's obligation there, so the check a
        # rendering emits is spanned there too (`_rendering_site`).  Keyed by
        # the desugared node's id, holding the node so the id stays its own.
        self._rendering_sites: dict[int, tuple[ast.Node, ast.Node]] = {}
        # R-1412 F3: the component type an enclosing construction hands
        # DOWN to a nested container literal standing in one of its
        # component positions, for a literal whose own span carries no
        # recorded target.  Keyed by the receiving node's id, holding the
        # node so the id stays its own, and registered only for the length
        # of that component's translation — so the type reaches the literal
        # the position names and nothing else translated beneath it.  See
        # `_handing_down` (operators.py).
        self._handed_down_types: dict[int, tuple[ast.Expr, object]] = {}
        # #773: structural-Eq helper functions this context generated, keyed by
        # the mangled `$eq_<type>` function name → its full WAT text.  Each
        # helper takes two i32 ADT pointers and returns i32 (1 = equal).  A
        # nested-ADT field recurses by calling another entry here (generated on
        # demand, deduped by name so a recursive/self-referential ADT emits one
        # function).  Merged into the CodeGenerator core after each function /
        # closure body compiles (functions.py / closures.py), then emitted once
        # at module assembly (assembly.py) — the same propagate-then-emit shape
        # as the host-import "needs" families.
        self._adt_eq_helpers: dict[str, str] = {}
        # Names of eq-helpers already requested (guards recursion during
        # generation before the body is stored in ``_adt_eq_helpers``).
        self._adt_eq_pending: set[str] = set()
        # #773 / PR #870 review: derivability oracle for the DIRECT `==` path
        # — the CodeGenerator's `_adt_satisfies_eq` bound method (the
        # structural-Eq oracle the `$eq` generator reads), injected via
        # `set_adt_eq_derivable` in functions.py / closures.py so there is
        # exactly ONE derivability implementation.  When None (a bare
        # WasmContext in unit tests), the gate is skipped and generation
        # proceeds as before.
        self._adt_eq_derivable: Callable[[str], bool] | None = None
        # #924: generated recursive show/hash helper functions, keyed by the
        # mangled `$show_<type>` / `$hash_<type>` function name → its full WAT
        # text.  A directly- (or mutually-) recursive ADT's `show`/`hash`
        # cannot render inline (unbounded depth), so it emits a self-calling
        # helper — one per recursive type — that recurses over the finite
        # value.  Mirrors `_adt_eq_helpers` (#773): merged into the
        # CodeGenerator core after each body compiles, emitted once at module
        # assembly, and guarded against re-entry via `_show_hash_pending`.
        self._show_hash_helpers: dict[str, str] = {}
        self._show_hash_pending: set[str] = set()
        # #1676: the Map and Set functions `vera.wasm.hamt` generates for
        # the operations this body calls, by name → WAT text, merged into
        # the CodeGenerator core like the helpers above; and the ones a host
        # calls, which the module exports (`_export_collection`).
        self._collection_helpers: dict[str, str] = {}
        self._collection_exports: set[str] = set()
        # #933: nesting-depth bound for the derived-helper generators
        # (`$show_<type>` / `$hash_<type>` / `$eq_<type>`).  A UNIFORMLY-
        # recursive ADT (`List<T>` whose tail is again `List<T>`) recurs on the
        # SAME parameterized type and is caught by the per-generator `_seen` /
        # `_..._pending` guards at generation depth 1 — one helper per type.  A
        # POLYMORPHICALLY-recursive (non-uniform) ADT
        # (`Box<T>` with a `Box<Box<T>>` field) mints a DISTINCT, strictly
        # deeper type at every descent (`Box<Box<Int>>`, `Box<Box<Box<Int>>>`,
        # …), so those guards never fire and generation recurs unboundedly into
        # a raw Python ``RecursionError`` on a check-green program — the exact
        # traceback-on-valid-input DESIGN.md principle 1 forbids.  These fields
        # cap the distinct-ptype expansion: on exceeding the cap the generator
        # returns the same "unsupported" signal an unrenderable field produces,
        # so the enclosing helper falls back to the clean E602 (show/hash) /
        # E613 (eq) skip that non-recursive-unsupported types already take.  The
        # cap sits far above every legitimate uniform shape (measured max
        # generation depth 1) yet far below Python's recursion limit, so the
        # bound degrades DETERMINISTICALLY regardless of that limit.  The cap
        # itself is shared with the Eq-derivability gate (see
        # ``vera.skip.DERIVED_HELPER_DEPTH_CAP``) so all three derived-helper
        # walks bound at the same depth.
        self._derived_helper_depth: int = 0
        self._derived_helper_depth_cap: int = DERIVED_HELPER_DEPTH_CAP
        # Function return WASM types for type inference:
        # fn_name → return_wasm_type (str | None)
        self._fn_ret_types: dict[str, str | None] = {}
        # Function return *Vera* type expressions, retained alongside
        # `_fn_ret_types` (#614): `_is_byte_expr` reads a call's declared
        # `@Byte` return from them.
        self._fn_ret_type_exprs: dict[str, ast.TypeExpr] = {}
        # #1542 (#1695): the composite-coercion walk's helpers
        # (`vera.wasm.coercion`); which positions a walk checks is the
        # obligation table's.
        self._init_component_coercion()
        # #865: per-parameter concrete-@Byte flags, for the call-site
        # int-literal → i32.const coercion (spec §11 — @Byte is i32).
        self._fn_byte_params: dict[str, tuple[bool, ...]] = {}
        # Closure compilation state — accumulated during translation
        # Each entry: (anon_fn, captures, closure_id)
        # captures: list of (type_name, outer_de_bruijn, wasm_type)
        self._pending_closures: list[
            tuple[ast.AnonFn, list[tuple[str, int, str]], int]
        ] = []
        # The closure id each AnonFn node of this context was lifted under
        # (#1695, 67b): a node translated at several lowering sites (a
        # measure at entry and at each self tail call, a refinement
        # predicate at each guard) is lifted once, so its rows have one
        # check each.  Its captures are a function of the node alone
        # (`_collect_free_vars`), so the one copy serves every site.
        self._lifted_closure_ids: dict[object, int] = {}
        # #1208: the naming environment — alias name -> body TypeExpr (for
        # FnType resolution) and alias name -> declared parameter names (for
        # generic aliases), as ONE value instead of two maps that could be
        # swapped independently and fall out of step (the #1184 mispairing).
        # Seeded empty; codegen calls `set_alias_env` before translation.
        self._alias_env: AliasEnv = EMPTY_ALIAS_ENV
        # #1268: lower a refinement predicate to a boundary guard over a
        # value already in a local.  Injected by codegen via
        # `set_refinement_guard_emitter`, because the two halves of a §2.6.5
        # guard live on opposite sides of this seam: the REPRESENTATION half
        # — which local, at what width, in what order relative to the value
        # on the stack — is this context's, while lowering it needs the string
        # pool's trap message, the `$vera.contract_fail` import flag and the
        # E617/E618 diagnostics, all of which are the generator's.  The same
        # injection shape as `set_adt_eq_derivable`.  `None` until installed:
        # a context translating a `throw` without it FAILS CLOSED (a loud
        # skip), never silently unguarded — see
        # `_emit_exn_payload_refine_guard`.  A lifted-closure context is
        # deliberately left at `None`: it carries no `effect_op_cells`, so no
        # `throw` there is a write boundary this could guard (it does not
        # compile at all today), and the closed failure is what a future
        # thread-through would meet rather than a silently unguarded payload.
        self._refinement_guard_emitter: (
            Callable[
                [ast.TypeExpr, int, str, WasmSlotEnv, ast.Node | None,
                 Row | None],
                list[str] | None,
            ]
            | None
        ) = None
        # Closure signature registry: sig_key -> (type_name, param/result WAT)
        self._closure_sigs: dict[str, str] = {}
        # Flags for resource requirements detected during translation
        self.needs_alloc: bool = False
        # Next closure id (may be overwritten by codegen)
        self._next_closure_id: int = 0
        # Next quantifier label id (for unique block/loop labels)
        self._next_quant_id: int = 0
        # Next handle expression label id (for unique try_table labels)
        self._next_handle_id: int = 0
        # Old state snapshots: type_name -> local_idx (for old() in postconditions)
        self._old_state_locals: dict[str, int] = {}
        # #517 — WASM tail-call optimization.  Populated by
        # ``set_tail_call_context`` with the obligation table's
        # ``ObligationTable.tail_calls`` (#1849): the ``id(FnCall)`` of
        # each call in tail position after which no check runs.  The
        # ``_translate_call`` site emits ``return_call $foo`` instead
        # of ``call $foo`` when the call's id is in this set AND its
        # WASM return type matches ``_self_ret_wt`` (return_call
        # requires the callee's signature to match the caller's).
        # ``_self_ret_wt`` is the current function's WASM return type
        # — needed for the type-match check.  Both default to "no
        # tail-call optimization" so ``WasmContext`` instances created
        # without these set (e.g. closure bodies — see
        # ``vera/codegen/closures.py``) emit plain ``call``.
        self._tail_call_sites: set[int] = set()
        self._self_ret_wt: str | None = None  # pragma: no mutate — equivalent: read only beside a tail-call site, and the empty default set holds none until `set_tail_call_context` sets this too
        #: The link name of the function being compiled when it is split
        #: into an entry and a body (#1851; ``set_tail_call_context``).
        self._split_name: str | None = None  # pragma: no mutate — equivalent: compared with a call's link name, which is never empty, so "" matches none as None does
        # #630 Tier 2 — interpolation-segment inference failures.
        # When `_translate_interpolated_string` can't classify a segment's
        # Vera type, it appends the offending `Expr` here and returns
        # None.  `CodeGenerator._compile_fn` harvests these and emits a
        # specific [E615] diagnostic before the fall-through [E602].
        # Pre-#630 the same path silently wrapped the segment in
        # `to_string(...)` which reads `i64` — an `i32_pair` value
        # (String/Array) would then trip `expected i64, found i32` at
        # WASM validation.  Converting the silent miscompilation into a
        # loud compile-time skip closes the ten triggers of the #602
        # bug class against any future inference gap (ADT types in
        # interpolation, novel composite kinds, etc.).
        self._interp_inference_failures: list[ast.Expr] = []
        # #632 — apply_fn closure arguments the checker did not type as a
        # function (#1516: any shape it did type compiles, a call
        # returning a closure and a cell read included).  Pre-#632 the
        # apply_fn translation site silently used the `"i64"` default
        # for the call_indirect sig, producing a WASM validation trap
        # with no source-located diagnostic.  Post-#632 the failing
        # closure_arg is appended here and the codegen base's
        # `_harvest_inference_failures` emits a specific [E616] before
        # falling through to [E602].
        self._apply_fn_inference_failures: list[ast.Expr] = []
        # #798: the checker's type of every expression, keyed by node
        # identity (``ast.Node.node_id``, #1679), threaded from the
        # CodeGenerator.  The integer-overflow guard reads it to classify an
        # arithmetic operand as @Int or @Nat using the SAME resolved type the
        # verifier's ``int_overflow`` obligation uses, so codegen guards
        # exactly the sites the verifier obligates.  Empty for a bare
        # WasmContext a test builds.
        self._expr_semantic_types: Mapping[int, object] = {}
        # #1525: the type of each node code generation builds after the
        # check (an interpolation's conversions, a desugared `compare`), by
        # the identity `InferenceMixin._built` gives it.  One table per
        # compilation, shared by every function's context, so a node built
        # where the program is rewritten is typed wherever it is lowered.
        self._built_types: dict[int, object] = {}
        # #2004: the `compare` calls code generation's Pass 1.6 reached,
        # by node identity, which `_translate_compare` lowers.  Empty for a
        # bare WasmContext a test builds.
        self._compare_calls: AbstractSet[int] = frozenset()
        # #820: the checker's TARGET type (``expected``) of every expression,
        # by node identity.  Consulted by ``_target_codegen_type`` — the
        # codegen dual of the verifier's ``_target_type_of`` — so the
        # narrowing guards fire at a tuple component / array element exactly
        # where the verifier obligates them.  Empty for a bare WasmContext.
        self._expr_target_types: Mapping[int, object] = {}
        # #1679: the instance each generic call calls, by the call's node
        # identity (`TypedProgram.call_targets`): a generic call is lowered
        # as a call of that instance's clone, named once from the typed
        # instantiation.
        self._call_targets: Mapping[int, Instance] = {}
        # #1525: the typed program, for the constructors' field types the
        # binder guards read a component's declaration from (the verifier's
        # source walk, `vera.narrowing.component_narrows`).  `None` for a
        # bare WasmContext, whose binders are guarded as before.
        self._typed_program: TypedProgram | None = None

    def _owned_ctor_layout(
        self, owner: str | None, ctor_name: str,
    ) -> "ConstructorLayout | None":
        """The layout of *ctor_name* as owned by *owner* (#1414).

        The single door every constructor lookup that KNOWS its owner goes
        through, so the reader and the writer cannot disagree about which
        ADT a name belongs to.  Falls back to the flat by-name table only
        when there is no owner to qualify by — a parsed reference the
        checker has already resolved — or when the owner's table was not
        threaded into this context.
        """
        if owner is None:
            # A PARSED reference, which the checker has already resolved;
            # there is no owner to qualify by and the flat map is the only
            # answer.  This is the common path.
            # ctor-owner-exempt: the documented no-owner path
            return self._ctor_layouts.get(ctor_name)
        # An owner-stamped reference whose owner does not declare the name
        # returns NO layout.  It is not a compiler bug and must not raise:
        # a program may legally redeclare a prelude type with FEWER
        # constructors (`private data Ordering { Less, Equal }` is
        # check-clean and verify-clean, §8.4.1), and the `compare`
        # desugaring still emits an owner-stamped `Greater` that the
        # program's own `Ordering` has no arm for.  An earlier form of this
        # method raised `CodegenInvariantError` there and turned that
        # program into an internal compiler error, where the caller's
        # `CodegenSkip` degrades it cleanly — the behaviour it had before
        # #1414 (PR #1419 review, finding B).
        #
        # Nor does it fall back to the flat by-name map: re-resolving an
        # owner-stamped reference by bare name is the defect this method
        # exists to prevent, and doing it here would reintroduce it at the
        # one site that knows better.  Returning None keeps that policy
        # (finding D).
        # NOTE: resolving an owner-stamped reference against the BUILT-IN
        # snapshot first was tried and reverted.  It repairs the
        # constructor's layout but not the RENDER side, which enumerates
        # `Ordering` out of the same ADT-name-keyed map and gets the user's
        # constructors — the two then disagree and the module fails to
        # load, which is worse than the clean skip below.  Both sides have
        # to become owner-aware together; see #1419's finding A/B note.
        own = self._adt_ctor_layouts.get(owner)
        if own is not None and ctor_name in own:
            return own[ctor_name]
        return None

    def set_expr_semantic_types(self, types: Mapping[int, object]) -> None:
        """Seed the checker's resolved-type side-table for the #798 overflow
        guard's Int/Nat operand classifier (mirrors the verifier's
        ``_resolved_type_of`` / ``_overflow_int_type``)."""
        self._expr_semantic_types = types

    def set_built_types(self, types: dict[int, object]) -> None:
        """Share the compilation's table of built nodes' types (#1525)."""
        self._built_types = types

    def set_compare_calls(self, calls: AbstractSet[int]) -> None:
        """Share the compilation's set of `compare` calls Pass 1.6 reached
        (#2004)."""
        self._compare_calls = calls

    def set_call_targets(self, targets: Mapping[int, Instance]) -> None:
        """Seed the instance each generic call calls (#1679)."""
        self._call_targets = targets

    def set_typed_program(self, typed: TypedProgram) -> None:
        """Share the typed program (#1525), whose constructors' field
        types the binder and destructure guards read."""
        self._typed_program = typed

    def set_expr_target_types(self, types: Mapping[int, object]) -> None:
        """Seed the checker's TARGET-type side-table (#820) for the
        narrowing guards' per-component target-type recovery
        (``_target_codegen_type`` — the dual of the verifier's
        ``_target_type_of``)."""
        self._expr_target_types = types

    def set_fn_ret_types(
        self, ret_types: dict[str, str | None],
    ) -> None:
        """Set function return WASM types for FnCall type inference."""
        self._fn_ret_types = ret_types

    def set_adt_eq_derivable(
        self, oracle: Callable[[str], bool],
    ) -> None:
        """Set the structural-Eq derivability oracle for direct `==` (#773).

        ``oracle`` is the CodeGenerator's ``_adt_satisfies_eq`` bound method,
        whose structural rule the check's ability judgment
        (``vera.typed._ability_refusals``, E613) holds every instance to, so
        the direct comparison path lowers exactly the types the check
        accepts.
        """
        self._adt_eq_derivable = oracle


    def set_fn_ret_type_exprs(
        self, ret_type_exprs: dict[str, ast.TypeExpr],
    ) -> None:
        """Set function return Vera-type exprs for richer inference (#614)."""
        self._fn_ret_type_exprs = ret_type_exprs

    def set_fn_byte_params(
        self, byte_params: dict[str, tuple[bool, ...]],
    ) -> None:
        """Set per-parameter concrete-@Byte flags for the call-site
        int-literal → i32.const coercion (#865)."""
        self._fn_byte_params = byte_params

    def set_alias_env(self, env: AliasEnv) -> None:
        """Set the naming environment for alias resolution (#1208).

        Replaces the former ``set_type_aliases`` / ``set_type_alias_params``
        pair.  The two maps have to be overlaid together — a module alias
        shadowing a *parameterised* prelude alias with a *non*-parameterised
        one must not inherit the prelude's parameter list (#1184) — so they
        travel as one value that cannot be half-updated.
        """
        self._alias_env = env

    def set_refinement_guard_emitter(
        self,
        emitter: Callable[
            [ast.TypeExpr, int, str, WasmSlotEnv, ast.Node | None,
             Row | None],
            list[str] | None,
        ],
    ) -> None:
        """Install the §2.6.5 refinement-predicate guard lowering (#1268).

        *emitter* takes ``(type_expr, value_local, message, env, at, row)``
        — *at* the node the per-module record locates the check at (#1479),
        *row* the obligation table row the guard is the runtime half of
        (#1695) — and returns
        the WAT that traps via ``$vera.contract_fail`` when the value in
        *value_local* violates *type_expr*'s predicate — or ``None`` when the
        type is unrefined, or refined over a base codegen emits no guard for
        (an erased ``@Unit``, a nested refinement).  Codegen binds it to
        ``CodeGenerator._emit_boundary_refinement_guard`` for THIS context, so
        the trap message interns into the shared string pool and the
        contract-fail import flag is raised on the generator that assembles
        the module.
        """
        self._refinement_guard_emitter = emitter

    def set_closure_id_start(self, start: int) -> None:
        """Set the starting closure ID for this context."""
        self._next_closure_id = start

    def set_closure_sigs(self, sigs: dict[str, str]) -> None:
        """Seed with accumulated module-level closure signatures.

        Each context independently numbers ``$closure_sig_N`` from zero.
        When multiple functions use closures with different signatures,
        the names collide after module-level merge.  By seeding the
        context with signatures already registered at module level, new
        signatures get unique numbers and existing ones reuse their names.
        """
        self._closure_sigs = dict(sigs)

    def set_result_local(self, local_idx: int) -> None:
        """Set the local index used for @T.result in postconditions."""
        self._result_local = local_idx

    def set_old_state_locals(
        self, locals_map: dict[str, int],
    ) -> None:
        """Set old-state snapshot locals for old() in postconditions."""
        self._old_state_locals = locals_map

    def set_tail_call_context(
        self, sites: set[int], self_ret_wt: str | None,
        split_name: str | None = None,
    ) -> None:
        """Configure tail-call optimization for the function being compiled.

        ``sites`` is the set of ``id(ast.FnCall)`` AST nodes the
        obligation table lets leave by ``return_call``
        (``ObligationTable.tail_calls``, #1849): the calls
        ``vera/tail_position.py`` finds in tail position, less those
        after which a check runs.  At translate
        time, ``_translate_call`` checks ``id(call) in sites`` plus
        the type-match condition (callee's WASM return type ==
        ``self_ret_wt``) before emitting ``return_call $foo``
        instead of ``call $foo``.

        Both arguments default to "no TCO" if never called — this
        is the right default for closure bodies and other contexts
        where the caller hasn't pre-computed tail-call sites.

        ``split_name`` is the link name of the function being compiled
        when the table splits it into an entry and a body (#1851): a call
        of it that leaves by ``return_call`` transfers to the body
        (``vera.binding.body_symbol``), and every other call of it is a
        call of the entry, whose check runs.
        """
        self._tail_call_sites = sites
        self._self_ret_wt = self_ret_wt
        self._split_name = split_name

    def get_old_state_local(self, type_name: str) -> int | None:
        """Get the local index holding the old() snapshot for a State type."""
        return self._old_state_locals.get(type_name)

    def _use_cell(self, cell: CellNames | None) -> None:
        """Record the State cell *cell*, which the code being emitted calls,
        for its declaration (#1744): the first use keeps its place."""
        cell, type_expr = self._cell_type(cell)
        self._cells_used.setdefault(cell.family, type_expr)

    def _use_tag(self, cell: CellNames | None) -> None:
        """Record the Exn tag *cell*, which the code being emitted throws or
        catches, for its declaration (#1744)."""
        cell, type_expr = self._cell_type(cell)
        self._tags_used.setdefault(cell.family, type_expr)

    @staticmethod
    def _cell_type(
        cell: CellNames | None,
    ) -> tuple[CellNames, ast.TypeExpr]:
        """*cell*, with the type expression it was written at, which its
        declaration derives the cell's width from.  Every producer of an
        op's cell (the declared row and each handler) records the cell
        beside the op's dispatch target, with its type expression, so an
        op with no cell, or a cell without one, has no declaration to be
        derived."""
        if cell is None or cell.type_expr is None:  # pragma: no cover — every producer threads both
            raise CodegenInvariantError(
                "an emitted State or Exn operation has no cell with a type "
                "expression, so its declaration has no width to be derived "
                "from", None)
        return cell, cell.type_expr

    def _bare_call_denotes_op(self, name: str) -> bool:
        """Is a BARE call to *name* here the effect operation? (#1284)

        Codegen's leg of :func:`~vera.slots.bare_call_denotes_user_fn`, over
        ``_scoped_fns`` — the names visible in the compiling declaration's
        LEXICAL scope, which is the table the checker resolves against.
        Every bare-call site that consults an op registry asks this first,
        so a name the checker resolved to a user declaration is lowered as
        the ordinary call the checker typed: the clause-inline dispatch, the
        host-cell intrinsics, the #1233 addressability gate, the three
        result-type inference sites, and ``_handle_exn_always_throws``'s
        ``throw_installed`` question, which is the same one for ``Exn``'s
        operation.

        Not for the QUALIFIED spelling: ``State.get(())`` names the effect,
        so no declaration can shadow it and the registries answer directly.

        NOT ``_known_fns`` (#1299).  That set is the registration table the
        guard rail reads, and it is flat by construction — every symbol the
        whole compilation absorbed, including a module's ``private fn get``,
        a public one a selective import excludes, and the bare key a
        ``forall<T>`` parent's ``where`` helper keeps beside its
        clone-qualified one.  Asked over it, this predicate answered
        "user-owned" at a site where the checker had resolved the operation:
        check-green source ran the invisible declaration's body where the
        widths agreed, and failed to load where they did not.
        """
        return not bare_call_denotes_user_fn(name, self._scoped_fns)

    def alloc_param(self) -> int:
        """Allocate a parameter slot (already in WASM signature).

        Returns the local index for this parameter.
        """
        idx = self._next_local
        self._next_local += 1
        return idx

    def alloc_local(self, wat_type: str) -> int:
        """Allocate a new local variable.  Returns local index."""
        idx = self._next_local
        name = f"$l{idx}"
        self._locals.append((name, wat_type))
        self._next_local += 1
        return idx

    def extra_locals_wat(self) -> list[str]:
        """Return WAT local declarations for non-parameter locals."""
        return [f"(local {name} {wt})" for name, wt in self._locals]

    def _emit_trap(
        self,
        emitter: str,
        *,
        row: Row | None,
        at: ast.Node | None = None,
        message: str | None = None,
        path: tuple[str, ...] = (),
    ) -> list[str]:
        """The single emission path of a named check's trap (#1479).

        Returns the instructions that raise *emitter*'s trap kind — the
        signal, then the ``unreachable`` — for the caller to splice inside
        the ``if`` that tests the check's condition.  Beside the emission it
        raises the signal's ``_needs_...`` flag (merged at every per-scope
        seam, so the import is declared wherever the call lands), interns
        *message* into the data section, and records the check for the
        per-module record.

        *emitter* is the caller's own :data:`vera.trap_registry.TRAP_EMITTERS`
        key, and the kind comes from its row rather than from the caller, so
        an emitter cannot raise a kind its row does not state.  *row* is the
        obligation table row the check is the runtime half of (#1695); a
        check with none is a :class:`CodegenInvariantError`, since code
        generation guards the table's rows and decides no guard of its own.
        *message* is required exactly for a kind whose sites carry their
        own (``TrapKind.site_message``) and refused for one that reports
        its canonical description.  *at* is the node the check's span is
        taken from, the row's own node unless the emitter stands elsewhere
        (``TrapEmitter.span``); *path* is where, inside the value *at*
        stands for, the checked value sits (``EmittedCheck.path``): empty
        for the value itself.
        """
        if at is None and row is not None:
            at = row.node
        emitter_row = TRAP_EMITTERS.get(emitter)
        if emitter_row is None or not emitter_row.per_site or emitter_row.via not in (
                "signal", "contract"):
            raise CodegenInvariantError(
                f"{emitter!r} is not a per-site signalling emitter in "
                "vera.trap_registry.TRAP_EMITTERS", at,
            )
        kind = TRAP_KINDS[emitter_row.kind]
        if kind.site_message != bool(message):
            raise CodegenInvariantError(
                f"{emitter}: trap kind {emitter_row.kind!r} "
                + ("needs a site message" if kind.site_message
                   else "reports its canonical description, not a message"),
                at,
            )
        if message:
            # Composed from the linked program, whose declarations carry
            # link names (#1694); the reader is shown the names as written,
            # a function's and a helper's included, so no site composes its
            # own spelling.
            from vera.binding import display_message
            message = display_message(message, self._fn_display_names)
        ptr, length = self.string_pool.intern(message) if message else (0, 0)
        if emitter_row.kind == "contract_violation":
            self._needs_contract_fail = True
        else:
            self._needs_trap = True
        return signal_instructions(
            emitter_row.kind, ptr, length,
            marker=self._record_check(row, emitter=emitter, at=at, path=path))

    def _record_check(
        self, row: Row | None, *, emitter: str, at: ast.Node | None = None,
        path: tuple[str, ...] = (),
    ) -> str:
        """Enter one check in the per-module record (#1479), by the
        obligation table row it is the runtime half of (#1695); returns the
        marker the instruction that IS the check must carry.

        *row* is the table's row; a check with none is a
        :class:`CodegenInvariantError`, the architectural cell of #1695:
        code generation guards rows and decides no guard of its own.
        *emitter* is the :data:`vera.trap_registry.TRAP_EMITTERS` key of
        the function emitting the check, *at* the node its span is taken
        from (``TrapEmitter.span`` says which node that is; the row's own
        node when the caller passes none), and *path* where inside that
        node's value the checked value sits.  The entry counts once for
        every copy of the marker in the assembled module and not at all
        when no copy survives — a translation thrown away, a function
        dropped after it compiled, a rendering spliced twice — so the
        caller only has to put the marker on its instruction.
        """
        if emitter not in TRAP_EMITTERS:
            raise CodegenInvariantError(
                f"trap emitter {emitter!r} is not in "
                "vera.trap_registry.TRAP_EMITTERS", at,
            )
        if row is None:
            raise CodegenInvariantError(
                f"{emitter}: a check at a node the obligation table lists "
                "no row for (#1695)", at,
            )
        return self._record_row_check(row, emitter=emitter, at=at, path=path)

    def _record_shared_check(self, *, emitter: str) -> str:
        """Enter the check of a generated helper shared by every rendering
        of its type (a recursive data type's `$show_<type>`, #1482): it
        belongs to no one call, so it names no row and no span, and each
        rendering's row is answered by the helper it reaches."""
        if emitter not in TRAP_EMITTERS:
            raise CodegenInvariantError(
                f"trap emitter {emitter!r} is not in "
                "vera.trap_registry.TRAP_EMITTERS", None,
            )
        check_id = next(_CHECK_IDS)
        self._emitted_checks[check_id] = (emitter, None, (), None)
        return check_marker(check_id)

    def _record_row_check(
        self, row: Row, *, emitter: str, at: ast.Node | None,
        path: tuple[str, ...],
    ) -> str:
        if not row.guard.check:
            raise CodegenInvariantError(
                f"{emitter}: a check for a row the obligation table holds "
                f"unguardable ({row.guard.reason}; #1695)", at,
            )
        check_id = next(_CHECK_IDS)
        self._emitted_checks[check_id] = (
            emitter, row.node if at is None else at, path, row.id)
        return check_marker(check_id)

    # -----------------------------------------------------------------
    # #1695 — the obligation table, read at every guard site
    # -----------------------------------------------------------------

    def set_obligation_table(self, table: ObligationTable) -> None:
        """Hand this context the typed program's obligation table."""
        self._obligations = table

    @property
    def obligations(self) -> ObligationTable:
        """The obligation table every guard site reads its row from."""
        table = self._obligations
        if table is None:
            raise CodegenInvariantError(
                "code generation runs with no obligation table (#1695)", None)
        return table

    def _row(
        self, node: ast.Node, kind: str, path: tuple[str, ...] = (), *,
        evaluation: Evaluation | None = None,
    ) -> Row | None:
        """The table's row of *kind* at *node* and *path*, at the current
        evaluation (the body's unless a measure's or a predicate's lowering
        is in progress), or ``None`` where the table lists none."""
        return self.obligations.row(
            node, kind, path,
            self._evaluation if evaluation is None else evaluation)

    def _rows(
        self, node: ast.Node, kind: str, path: tuple[str, ...] | None = None,
        *, evaluation: Evaluation | None = None,
    ) -> list[Row]:
        """Every row of *kind* at *node* (at every path when *path* is
        ``None``), at the current evaluation."""
        return self.obligations.rows_of(
            node, kind, path,
            self._evaluation if evaluation is None else evaluation)

    def _checked(self, row: Row | None) -> bool:
        """Whether *row* is one code generation emits a check for: a row
        with a check of its own (not one another row's check answers)."""
        return row is not None and row.guard.check and row.answered_by is None

    def _clause_evaluation(self, call: ast.Node) -> Evaluation:
        """The evaluation of a State clause inlined at the operation *call*
        (#1695): the chain of inlining sites down to it, since a clause
        body inlined inside another's copy is a copy of its own per copy
        of the outer one."""
        chain = (self._evaluation[1:]
                 if self._evaluation and self._evaluation[0] == "clause" else ())
        return ("clause", *chain, call.node_id)

    @contextmanager
    def _evaluating(self, evaluation: Evaluation) -> Iterator[None]:
        """While a measure, a refinement predicate or an inlined clause is
        lowered, the rows its operations read are the ones of that
        evaluation."""
        saved = self._evaluation
        self._evaluation = evaluation
        try:
            yield
        finally:
            self._evaluation = saved

    def _self_tail_calls(self, decl: ast.FnDecl) -> list[ast.FnCall]:
        """The self-recursive calls in tail position of *decl*'s body, in
        the order the body holds them: the order the table lists a
        measure's re-evaluation rows in, and the order `_compile_fn`
        splices the self-tail prefix in.  The table's predicate, over the
        same typed program, so a clone's self call is one here too."""
        return self_tail_calls(decl, self._typed_program)

    def _first_self_tail_call(self, decl: ast.FnDecl) -> ast.FnCall | None:
        calls = self._self_tail_calls(decl)
        return calls[0] if calls else None

    def _rekey_checks(
        self, lines: list[str], evaluation: Evaluation,
    ) -> list[str]:
        """*lines* with every record marker replaced by a fresh entry naming
        the row of the same node, kind and path at *evaluation* (#1695):
        a rendering spliced at several sites, the self-tail prefix, is
        rendered once, and each copy answers its own site's rows."""
        def rekey(match: re.Match[str]) -> str:
            emitter, at, path, row_id = self._emitted_checks[
                int(match.group(1))]
            if row_id is None:
                return match.group(0)  # a shared helper's: no row to re-key
            row = self.obligations.rows[row_id]
            again = self.obligations.row(
                row.node, row.kind, row.path, evaluation)
            if again is None:
                raise CodegenInvariantError(
                    f"{emitter}: the obligation table lists no row of "
                    f"evaluation {evaluation!r} for a spliced check "
                    "(#1695)", at)
            return self._record_check(again, emitter=emitter, at=at, path=path)

        # One pass per line: `sub` never rescans its own replacement, so
        # the fresh marker is not re-keyed again.
        return [CHECK_MARKER_RE.sub(rekey, line) for line in lines]

    def _register_rendering_site(self, node: ast.Node, site: ast.Node) -> None:
        """Record that *node*, a node code generation built to render a value,
        stands for *site* in the source (#1482): a `show(...)` call, or an
        interpolated part."""
        self._rendering_sites[id(node)] = (node, site)

    def _rendering_site(self, node: ast.Node) -> ast.Node:
        """The source node *node* renders for (see
        :meth:`_register_rendering_site`), or *node* itself when it is one."""
        entry = self._rendering_sites.get(id(node))
        return entry[1] if entry is not None and entry[0] is node else node

    # -----------------------------------------------------------------
    # #1212 — the @Byte write boundary's literal width
    # -----------------------------------------------------------------


    # -----------------------------------------------------------------
    # Expression translation
    # -----------------------------------------------------------------

    def translate_expr(
        self, expr: ast.Expr, env: WasmSlotEnv
    ) -> list[str] | None:
        """Translate a Vera AST expression, scoping its GC shadow roots.

        THE root-lifetime rule (#1371), stated once: an expression's shadow
        roots live exactly as long as the expression is forming its value.
        Lower the expression, restore ``$gc_sp`` to where it stood before,
        and re-root the value itself when the value is a heap pointer — so
        what survives an expression is the one thing it produced, and its
        temporaries are gone.

        Before this, every root a lowering made lived for the FRAME: the only
        reclamation was the function epilogue's ``$gc_sp`` restore, which runs
        once, on the way out.  So a frame's shadow use grew with the number of
        pointer-producing expressions its body contained, whether or not any
        of them were still live — ``string_length(string_concat(s, "y"))``
        repeated K times cost K permanent roots for K values that died
        immediately.  With the shadow stack at 4 096 roots, the depth a
        recursion could reach was a function of how much its body allocated
        on the way past, and overflow is a bare ``unreachable``.  #1322 was
        this defect in its match-shaped form; ``_scope_match_shadow_roots``
        was its match-shaped fix, and this is that fix generalised — one
        discipline, one place, with the match as an ordinary case of it.

        Returns a list of WAT instruction strings, or None if the
        expression contains unsupported constructs (function skipped).
        """
        instructions = self._translate_expr_unscoped(expr, env)
        if instructions is None:
            return None
        # #1542 (#1695): an opaque value the obligation table lists
        # composite rows at is walked along each row's tree after it is
        # translated (`vera.wasm.coercion`).
        for row in self._walk_rows(expr):
            instructions = self._walk_coerced_value(expr, instructions, row)
        return self._end_never(
            expr, self._scope_shadow_roots(expr, instructions))

    def _end_never(
        self, expr: ast.Expr, instructions: list[str]
    ) -> list[str]:
        """*instructions*, the code of *expr*, ended where control stops
        when *expr* is of type `Never` (#1870).

        An expression of type `Never` does not complete, and its code
        pushes nothing.  The validator must be told that control stops
        there, or the code around it, which expects the value of the type
        the expression stands in for, does not validate: an `if` or a
        `match` whose arms all throw ends in a result-less ``end``, after
        which the stack is empty, not polymorphic.  Every expression's
        lowering leaves through :meth:`translate_expr`, so the rule is
        stated here, once, and no lowering that holds such an expression
        (an operator, a call, a constructor, a ``let``, a condition) has
        a rule of its own for it.

        The code already ends so when its last instruction is one after
        which the stack is polymorphic, of the ones code generation emits
        as an expression's last: ``throw`` (a `throw`), ``unreachable``
        (``IO.exit``, a divergent ``handle[Exn]``, a trap) and
        ``return_call`` (a self tail call).  ``br`` and ``return`` are
        polymorphic too, but code generation emits them only inside a
        runtime helper or a parse loop, never as an expression's last
        top-level instruction, so they are not looked for.  Any other
        ending gains an ``unreachable``, which control never reaches."""
        if self._holds_nothing(expr) != "never":
            return instructions
        stop = "unreachable"
        last = instructions[-1].split() if instructions else []
        if last and last[0] in (
                "throw",
                "return_call",  # pragma: no mutate — equivalent today: a `Never` expression ending in one is a self tail call of a function declared to return `Never`, which code generation drops (#1909); dropped from the set, it would gain an `unreachable` never reached
                stop):
            return instructions
        return [*instructions, stop]

    def _scope_shadow_roots(
        self, expr: ast.Expr, instructions: list[str]
    ) -> list[str]:
        """Wrap *instructions* in a ``$gc_sp`` save / restore / re-root.

        The emission discipline is the function epilogue's, verbatim
        (``gc_prologue`` / ``gc_epilogue`` in ``vera/codegen/functions.py``):
        save, lower, restore, push the result back if it is a pointer.

        Emitted ONLY when this expression's lowering actually pushed
        (:func:`contains_shadow_push`).  That is not an optimisation.  A
        function whose lowering never sets ``needs_alloc`` gets no ``$gc_sp``
        global at all, so an unconditional wrapper would read a global that
        does not exist; and gating on the push keeps the emitted WAT of every
        non-rooting expression — every literal, every slot reference, every
        scalar arithmetic tree — byte-identical.

        The re-root is load-bearing, and measured rather than asserted:
        delete it and ``TestMatchResultReRootIsLoadBearing1322`` reads back a
        freed-and-reused block.  The cells that show it need all three of a
        result that is NOT ``let``-bound (a ``let`` roots what it binds and
        supplies the missing root), a sibling call argument that allocates
        while the result sits on the operand stack, and an assertion on
        CONTENT — a freed block nothing has overwritten yet still reads back
        correctly, so a length check passes on a real use-after-free.  Those
        cells are this change's canary in the other direction too: a restore
        placed too EAGERLY fails them the same way.

        Declines, leaving the instructions untouched, when the expression's
        stack shape is unrecoverable.  Guessing it wrong is not a missed
        reclamation but invalid WASM (a ``local.set`` against an empty
        operand stack), so an unknown shape keeps the pre-#1371 behaviour:
        the root outlives its value, which is wasteful and sound.
        """
        if not contains_shadow_push(instructions):
            # Nothing to reclaim — but a CALL still LANDS a value that no
            # root holds yet, and the next sibling to be evaluated may
            # allocate over it.
            return self._root_landed_value(expr, instructions)
        if not self.needs_alloc:
            # A push was emitted, so `$gc_sp` must have been declared.  Every
            # producer sets the flag beside its push; a new one that forgets
            # would emit a module referencing an undeclared global, and this
            # says so at the seam rather than at WAT assembly.
            raise CodegenInvariantError(
                f"{type(expr).__name__} lowering emitted a GC shadow push "
                "without setting needs_alloc, so `$gc_sp` would not be "
                "declared"
            )
        shape = self._stack_shape_of(expr)
        if shape == "unknown":
            return instructions
        save_local = self.alloc_local("i32")
        scoped = ["global.get $gc_sp", f"local.set {save_local}"]
        scoped.extend(instructions)
        restore = [f"local.get {save_local}", "global.set $gc_sp"]
        if shape == "void":
            scoped.extend(restore)
            return scoped
        if shape == "i32_pair":
            # (ptr, len): the pointer half is a heap pointer by construction
            # — the pair convention has no non-pointer form.
            ret_ptr = self.alloc_local("i32")
            ret_len = self.alloc_local("i32")
            scoped.append(f"local.set {ret_len}")
            scoped.append(f"local.set {ret_ptr}")
            scoped.extend(restore)
            scoped.extend(gc_shadow_push(ret_ptr))
            scoped.append(f"local.get {ret_ptr}")
            scoped.append(f"local.get {ret_len}")
            return scoped
        ret_local = self.alloc_local(shape)
        scoped.append(f"local.set {ret_local}")
        scoped.extend(restore)
        if shape == "i32" and self._expr_result_is_pointer(expr):
            scoped.extend(gc_shadow_push(ret_local))
        scoped.append(f"local.get {ret_local}")
        return scoped

    def _scope_statement_roots(
        self,
        stmt_instrs: list[str],
        before_env: WasmSlotEnv,
        after_env: WasmSlotEnv,
        save_local: Callable[[], int],
    ) -> list[str]:
        """Give one statement's GC shadow roots STATEMENT lifetime (#1371).

        Restores ``$gc_sp`` to where the statement found it and then roots
        what the statement BOUND — the environment delta — so a statement
        leaves behind exactly its bindings and none of the temporaries that
        produced them.  An expression statement binds nothing, so its value
        and every intermediate that built it are reclaimed; a `let` leaves
        one root per heap-pointer binding, which is correct, since a binding
        is live to the end of its block.

        Which bindings are heap pointers is the rule the producers used
        before this consolidated them: a pair binding roots its pointer half,
        and any other ``i32`` binding whose type is not an inline scalar
        roots its local.  Reading it off the delta means a binding is rooted
        once, by one rule, wherever it came from — `let`, pair-`let` or
        `let`-destructure.

        Nothing allocates between the restore and the pushes that follow it,
        so the bindings are never unrooted across a collection point.
        """
        roots = self._binding_roots(before_env, after_env)
        if not contains_shadow_push(stmt_instrs):
            # No temporaries to reclaim.  A binding may still need its root
            # — `let @String = "literal";` roots a pointer without having
            # pushed anything to get it.
            if not roots:
                return stmt_instrs
            scoped = list(stmt_instrs)
            self.needs_alloc = True
            for local_idx in roots:
                scoped.extend(gc_shadow_push(local_idx))
            return scoped
        save = save_local()
        scoped = ["global.get $gc_sp", f"local.set {save}"]
        scoped.extend(stmt_instrs)
        scoped.append(f"local.get {save}")
        scoped.append("global.set $gc_sp")
        for local_idx in roots:
            scoped.extend(gc_shadow_push(local_idx))
        return scoped

    def _binding_roots(
        self, before_env: WasmSlotEnv, after_env: WasmSlotEnv
    ) -> list[int]:
        """The WASM locals a statement bound that hold heap pointers.

        A pair binding (`String` / `Array<T>`) contributes its POINTER half,
        which is the local the environment carries; the length lives at
        ``local + 1`` and is a byte count, not a reference.  Any other
        ``i32`` binding is a heap pointer unless its type is one of the
        inline scalars — the `_INLINE_I32_TYPES` question, deliberately, and
        not `is_gc_pointer_base`: rooting a host handle is what the `let`
        rooting has always done, and narrowing that here would be a
        reachability change riding a lifetime change.  Both are read off
        the binding's checked type, which the environment carries
        (:meth:`InferenceMixin._holds_pointer`, #1525).
        """
        roots: list[int] = []
        for type_name, local_idx in after_env.bindings_added_since(before_env):
            ty = after_env.type_at(local_idx)
            if ty is None:
                raise CodegenInvariantError(
                    f"a statement bound @{type_name} with no checked type, "
                    "so whether it is a GC root is unknown", None)
            if self._holds_pointer(ty):
                roots.append(local_idx)
        return roots

    def _root_landed_value(
        self, expr: ast.Expr, instructions: list[str]
    ) -> list[str]:
        """Root a heap value a CALL just landed, when nothing else has (#1379).

        The other half of the root-lifetime rule.  Its first half says a
        value's roots die when the value does; this one says they must EXIST
        from the moment the value lands.  A call is exactly that moment, and
        a call's result arrives on the operand stack — where the conservative
        scan cannot see it — so anything evaluated next that allocates can
        sweep it before it is ever stored.

        Whether the callee already rooted it is not something the call SITE
        can know, and that ignorance was the bug: a Vera function's epilogue
        re-roots its return value into the caller's shadow stack, but a HOST
        import has no epilogue, so `decimal_from_string("7")` left its
        `Option<Decimal>` on the stack unrooted while the sibling argument
        `decimal_from_int(0)` allocated over it — `check`-green,
        `verify`-green, and wrong at every one of 200 heap layouts (#1379).
        Rooting at the landing site is the rule that does not have to ask:
        the redundant root a Vera callee's epilogue already planted costs one
        slot, which the enclosing scope reclaims, and the missing root costs
        the value.

        This replaces the per-site ``_emit_root_result`` calls that six
        migrated Map / Set builtins carried.  Six sites remembering to root
        is the shape a rule exists to retire — the Decimal siblings beside
        them never got one.

        Only ``i32`` / ``i32_pair`` results of call-shaped expressions are
        rooted.  A ``SlotRef`` or literal NAMES a value its binder already
        rooted rather than producing one, and a constructor or array literal
        pushed at its own ``$alloc`` and so took the branch above.
        """
        if not isinstance(
            expr, (ast.FnCall, ast.QualifiedCall, ast.ModuleCall)
        ):
            return instructions
        shape = self._stack_shape_of(expr)
        if shape == "i32_pair":
            ret_ptr = self.alloc_local("i32")
            ret_len = self.alloc_local("i32")
            rooted = list(instructions)
            self.needs_alloc = True
            rooted.append(f"local.set {ret_len}")
            rooted.append(f"local.set {ret_ptr}")
            rooted.extend(gc_shadow_push(ret_ptr))
            rooted.append(f"local.get {ret_ptr}")
            rooted.append(f"local.get {ret_len}")
            return rooted
        if shape == "i32" and self._expr_result_is_pointer(expr):
            ret_local = self.alloc_local("i32")
            rooted = list(instructions)
            self.needs_alloc = True
            rooted.append(f"local.set {ret_local}")
            rooted.extend(gc_shadow_push(ret_local))
            rooted.append(f"local.get {ret_local}")
            return rooted
        return instructions

    def _stack_shape_of(self, expr: ast.Expr) -> str:
        """What *expr*'s lowering leaves on the operand stack.

        A shape recorded BY the lowering wins (#1371).  Most kinds answer the
        same in any context, but a ``handle`` expression's value is its
        body's, and the body's ops resolve through the effect-op registries
        that handler installs — which exist only while it is being lowered,
        and are keyed by bare op name, so two nested handlers' ``get``s are
        indistinguishable once the inner one is popped.  Asked from here,
        afterwards, a ``handle[State<Nat>]`` nested in a
        ``handle[State<Option<Int>>]`` answered with the OUTER ``get``:
        ``i32`` for a body worth ``i64``, and the wrapper then emitted
        ``local.set`` at the wrong width.  So the lowering records the answer
        at the one moment it is computable and this reads the record, rather
        than re-deriving it in a context that no longer holds.
        """
        recorded = self._scoped_expr_shape.get(id(expr))
        if recorded is not None:
            return recorded
        return self._compute_stack_shape(expr)

    def _compute_stack_shape(self, expr: ast.Expr) -> str:
        """Derive *expr*'s operand-stack shape from the CURRENT context.

        One of ``"void"``, ``"i32_pair"``, a WAT value type, or
        ``"unknown"``.  Reads the two predicates the rest of codegen already
        decides stack shape with — ``_is_void_expr`` and
        ``_is_pair_result_expr``, the pair that ``translate_block`` consults
        to decide how many ``drop``s an expression statement needs — before
        falling back to the width inferencer, so the scoping wrapper and the
        drop it may sit beside can never disagree about how many words are
        there.
        """
        if self._is_void_expr(expr):
            return "void"
        if self._is_pair_result_expr(expr):
            return "i32_pair"
        width = self._expr_width(expr)
        if width in ("i32", "i64", "f64"):
            return width
        if width == "i32_pair":
            return "i32_pair"
        return "unknown"

    def _expr_result_is_pointer(self, expr: ast.Expr) -> bool:
        """Whether an ``i32``-lowered result must be re-rooted (#1371).

        Decided by :func:`is_gc_pointer_base` over the REPRESENTATION base of
        the expression's Vera type — the same rule, from the same function,
        that the function and closure epilogues use for their return values.

        Defaults to ``True`` when the Vera type is unrecoverable.  The two
        errors are not symmetric: re-rooting a non-pointer costs one shadow
        slot and one candidate the mark phase's heap-range guard rejects,
        while failing to re-root a pointer hands the value to the next
        collection.  An unknown type takes the inert error.
        """
        vera_type = self._type_name_of(expr)
        if vera_type is None:
            return True
        head = vera_type.split("<", 1)[0]
        return is_gc_pointer_base(self._resolve_base_type_name(head))

    def _translate_expr_unscoped(
        self, expr: ast.Expr, env: WasmSlotEnv
    ) -> list[str] | None:
        """Translate a Vera AST expression to WAT instructions.

        The per-kind dispatch.  Callers go through
        :meth:`translate_expr`, which adds the #1371 root scoping around
        whatever this returns.  Each class's translation is its arm in
        ``_TRANSLATE_ARMS``, a ``vera.fold.dispatch`` table, so every `Expr`
        class has one; a hole, which the check rejects, has the refusal.
        """
        arm = _TRANSLATE_ARMS.get(type(expr))
        if arm is None:
            _no_translator(self, expr, env)
        return arm(self, expr, env)

    # -----------------------------------------------------------------
    # Blocks and statements
    # -----------------------------------------------------------------

    def translate_block(
        self, block: ast.Block, env: WasmSlotEnv
    ) -> list[str] | None:
        """Translate a block: process statements, then final expression.

        Each statement is a GC root scope (#1371).  A statement's lowering
        may root any number of temporaries — the allocations inside a `let`'s
        right-hand side, the intermediates of an expression statement whose
        value is dropped — and every one of them is dead the moment the
        statement ends.  What outlives a statement is exactly what it BOUND,
        so the statement restores ``$gc_sp`` to where it stood on entry and
        then roots its new bindings, read from the environment delta.

        That delta is why one rule decides which of a statement's bindings
        are heap pointers and roots each exactly once, where before `let`,
        pair-`let` and `let`-destructure each pushed for themselves — and a
        scoped restore would have had to know, per producer, what to put
        back.

        `let` and pair-`let` had their producer pushes removed; `let`-DESTRUCTURE
        still pushes its own (``_destructure_let`` in ``vera/wasm/data.py``),
        and that is correct rather than an oversight.  Those pushes land
        inside the statement's instructions, so the restore below reclaims
        them and the delta then plants the surviving root — one live root per
        binding either way.  Removing them would be safe too; leaving them is
        a smaller diff over a path whose field loads produce addresses that
        live in no other local (#705/#707).
        """
        current_env = env
        instructions: list[str] = []
        # One save local for the whole block: each statement re-snapshots it,
        # so the K statements of a block share a local rather than each
        # taking one.  Allocated on the first statement that needs it, so a
        # block whose statements root nothing declares no extra local and its
        # emitted WAT is unchanged.
        stmt_save: int | None = None

        def save_local() -> int:
            """The block's shared ``$gc_sp`` snapshot local, allocated once.

            Called only by a statement scope that is actually emitting a
            restore, so a block whose statements root nothing declares no
            extra local.
            """
            nonlocal stmt_save
            if stmt_save is None:
                stmt_save = self.alloc_local("i32")
            return stmt_save

        for stmt in block.statements:
            stmt_env = current_env
            stmt_instrs: list[str] = []
            if isinstance(stmt, ast.LetStmt):
                # The binding's slot name keys the slot environment as the
                # checker binds it; its width, pair-ness and GC-rootness are
                # the declared type's as the checker resolved it, a
                # parameterised alias's target under its arguments (#1525).
                type_name = self._type_expr_to_slot_name(stmt.type_expr)
                if type_name is None:
                    raise CodegenSkip(
                        stmt, "let binding type has no slot name"
                    )
                declared = self._type_of(stmt.type_expr)
                wat_t = self._declared_width(stmt.type_expr)
                # #865: `@Byte` is i32 (spec §11), but an int literal defaults
                # to `i64.const`.  The bidirectional checker accepts a 0..255
                # literal bound to a `@Byte` (incl. a `{ @Byte | P }`
                # refinement) let target — mark it so it lowers at i32 and
                # matches the i32 Byte local.  Sibling of the call-argument
                # coercion; a non-literal Byte value already yields i32.
                # #1212: the marking descends `if` / `match` / `Block` joins to
                # their literal LEAVES, so `let @Byte = if c then { 1 } else
                # { 2 }` — check-green, and invalid WASM while only a top-level
                # literal was coerced — lowers at i32 in every arm.
                val_instrs = self.translate_expr(stmt.value, current_env)
                if val_instrs is None:
                    return None
                # Pair bindings (String, Array<T>) need two locals: (ptr, len)
                if wat_t == "i32_pair":
                    # The whole representation, through the shared binding
                    # (#1466): a pair is two consecutive locals and the slot
                    # env reads the length from the one after the pointer, so
                    # the adjacency is a property of the type rather than of
                    # two `alloc_local` calls written in a row.
                    binding = bind_slot_value_from_stack(
                        self.alloc_local, "i32_pair")
                    ptr_idx = binding.slot_local
                    stmt_instrs.extend(val_instrs)
                    stmt_instrs.extend(binding.load)
                    # #846: a host-import pair (``IO.args`` → Array<String>,
                    # ``IO.read_line`` → String) is rooted only host-side
                    # during construction, so without a root here the next
                    # alloc sweeps the block while the (ptr, len) locals still
                    # point at it.  The root is now planted by the statement
                    # scope below, from the environment delta, alongside every
                    # other binding's (#1371) — pushing here as well would
                    # root one address twice and hold the duplicate for the
                    # rest of the frame.
                    # #765: refined pair-typed let binding, guarded over the
                    # pointer half — the same representation the refined
                    # String / Array parameter and return guards check.
                    stmt_instrs.extend(self._emit_bind_refine_guard(
                        stmt.type_expr, ptr_idx, "let binding", stmt,
                        current_env, row=self._row(stmt.value, "refine_bind"),
                    ))
                    current_env = current_env.push(
                        type_name, ptr_idx, declared)
                    instructions.extend(self._scope_statement_roots(
                        stmt_instrs, stmt_env, current_env, save_local))
                    continue
                if wat_t is None or wat_t == "unit":
                    raise CodegenSkip(
                        stmt,
                        f"let binding type {type_name!r} has no WASM representation",
                    )
                local_idx = self.alloc_local(wat_t)
                # #552: guard an @Int -> @Nat let narrowing at runtime
                # when the verifier could not discharge `value >= 0`
                # statically (Tier 3), or when codegen runs without
                # `vera verify`.  The guard never trips on a provably-@Nat
                # value, mirroring the #520 subtraction guard's
                # belt-and-suspenders role.  Alias-aware (`type Age = Nat`)
                # via `_resolve_base_type_name` so an alias/refined @Nat let
                # target is guarded too (CR #756).
                # #1695: the value's `nat_bind` row is the decision.  A
                # `@Byte` target's literals were already marked before the
                # translation above, so `val_instrs` is the i32 lowering —
                # nothing to override here (#865 / #1212).
                stmt_instrs.extend(self._guard_nat_narrowing(
                    val_instrs, stmt.value))
                stmt_instrs.append(f"local.set {local_idx}")
                # #765: the refined twin of the `@Nat` sign guard above.  A
                # `let @Pos = <@Int>` narrows into a refined slot with no
                # boundary between it and the rest of the block, exactly as
                # the pattern binds in `data.py` do; every statement after it
                # then reads a slot whose predicate nothing established.
                stmt_instrs.extend(self._emit_bind_refine_guard(
                    stmt.type_expr, local_idx, "let binding", stmt,
                    current_env, row=self._row(stmt.value, "refine_bind"),
                ))
                # #705: a heap-pointer let binding must be rooted, or a
                # later allocation in the same block (a ``set_to_array``
                # host call after ``let @Set = build_set()``) reclaims it.
                # The root is planted by the statement scope below, from the
                # environment delta (#1371); rooting here as well would hold
                # a duplicate of the same address for the rest of the frame.
                current_env = current_env.push(type_name, local_idx, declared)
            elif isinstance(stmt, ast.ExprStmt):
                value_instrs = self.translate_expr(stmt.expr, current_env)
                if value_instrs is None:
                    return None
                stmt_instrs.extend(value_instrs)
                # Drop the value if the expression produces one.
                # QualifiedCalls (effect ops like IO.print) return void.
                # UnitLit produces nothing.
                if stmt_instrs and not self._is_void_expr(stmt.expr):
                    if self._is_pair_result_expr(stmt.expr):
                        stmt_instrs.extend(["drop", "drop"])
                    else:
                        stmt_instrs.append("drop")
            elif isinstance(stmt, ast.LetDestruct):
                result = self._translate_let_destruct(stmt, current_env)
                if result is None:
                    return None
                destr_instrs, current_env = result
                stmt_instrs.extend(destr_instrs)
            else:
                # Unknown statement type
                raise CodegenSkip(
                    stmt,
                    f"unsupported statement type {type(stmt).__name__}",
                )
            instructions.extend(self._scope_statement_roots(
                stmt_instrs, stmt_env, current_env, save_local))

        # Final expression
        expr_instrs = self.translate_expr(block.expr, current_env)
        if expr_instrs is None:
            return None
        # #758/#983 — guard a narrowing @Nat-return leaf inline (per-leaf, not
        # whole-body).  A no-op unless this exact trailing expr is a collected
        # narrowing return leaf; this covers the top-level body's trailing expr
        # AND every if-branch trailing expr (branches are Blocks routed here by
        # `_translate_if`).
        expr_instrs = self._guard_nat_return_leaf(block.expr, expr_instrs)
        instructions.extend(expr_instrs)
        return instructions

    # -----------------------------------------------------------------
    # Helpers
    # -----------------------------------------------------------------

    def _is_void_expr(self, expr: ast.Expr) -> bool:
        """Whether *expr* leaves no value on the WASM stack: the checker
        typed it `Unit`, a type that erases to it, or `Never` (#1525).

        An expression statement's `drop`s and the stack shape the scoping
        wrapper keeps read this and :meth:`_is_pair_result_expr`, so the
        words the value occupies are the width of its checked type.  An
        expression with no type is refused, never read as one that leaves
        nothing: a value it leaves would then have no `drop`, and no root
        across the scope that restores the shadow stack."""
        if self._type_of(expr) is None:
            raise CodegenInvariantError(
                "an expression the check did not type reached code "
                "generation, which reads the words it leaves on the stack "
                "off its checked type", expr)
        return self._expr_width(expr) is None

    def _is_pair_result_expr(self, expr: ast.Expr) -> bool:
        """Whether *expr* leaves a ``(ptr, len)`` pair on the WASM stack: the
        checker typed it `String` or `Array<T>` (or a refinement or a
        `Future` of one), not this namespace's own `data Array`."""
        return self._expr_width(expr) == "i32_pair"


# =====================================================================
# `_translate_expr_unscoped`: one arm per expression class
# =====================================================================

def _translate_int_lit(
    ctx: WasmContext, expr: ast.IntLit, env: WasmSlotEnv,
) -> list[str] | None:
    # A literal the checker typed `Byte` (spec §4.2: a literal in a `@Byte`
    # context, a branch of a join flowing into one included, #1212) is the
    # i32 it is held in; every other integer literal is an i64.
    if ctx._expr_width(expr) == "i32":
        return [f"i32.const {expr.value}"]
    return [f"i64.const {expr.value}"]


def _translate_module_call(
    ctx: WasmContext, expr: ast.ModuleCall, env: WasmSlotEnv,
) -> list[str] | None:
    # #1694: the link step (`vera.binding.link`) rewrites every qualified
    # call the resolver pass binds into a plain call of its target's link
    # name, and the checker refuses every one it cannot bind, so a
    # qualified call reaching code generation is a program that was not
    # checked.  Refused loudly, never lowered to whatever a bare name
    # happens to reach.
    raise CodegenSkip(
        expr,
        f"qualified call '{'.'.join(expr.path)}::{expr.name}' was not bound "
        "to a declaration by the resolver pass")


def _no_translator(
    ctx: WasmContext, expr: ast.Expr, env: WasmSlotEnv,
) -> NoReturn:
    raise CodegenSkip(
        expr, f"no translator for expression type {type(expr).__name__}"
    )


_TranslateArm = Callable[[WasmContext, Any, WasmSlotEnv], "list[str] | None"]

#: The WAT an expression translates to, by class.
_TRANSLATE_ARMS: Mapping[type[ast.Expr], _TranslateArm] = fold.dispatch(
    "_translate_expr_unscoped", {
        ast.IntLit: _translate_int_lit,
        ast.BoolLit: lambda ctx, e, env: [f"i32.const {1 if e.value else 0}"],
        ast.FloatLit: lambda ctx, e, env: [f"f64.const {e.value}"],
        # Unit produces no value on the stack.
        ast.UnitLit: lambda ctx, e, env: [],
        ast.SlotRef: lambda ctx, e, env: ctx._translate_slot_ref(e, env),
        ast.BinaryExpr: lambda ctx, e, env: ctx._translate_binary(e, env),
        ast.UnaryExpr: lambda ctx, e, env: ctx._translate_unary(e, env),
        ast.IfExpr: lambda ctx, e, env: ctx._translate_if(e, env),
        ast.Block: lambda ctx, e, env: ctx.translate_block(e, env),
        ast.FnCall: lambda ctx, e, env: ctx._translate_call(e, env),
        ast.QualifiedCall:
            lambda ctx, e, env: ctx._translate_qualified_call(e, env),
        ast.ModuleCall: _translate_module_call,
        ast.StringLit: lambda ctx, e, env: ctx._translate_string_lit(e),
        ast.InterpolatedString:
            lambda ctx, e, env: ctx._translate_interpolated_string(e, env),
        ast.ResultRef: lambda ctx, e, env: ctx._translate_result_ref(),
        ast.ConstructorCall:
            lambda ctx, e, env: ctx._translate_constructor_call(e, env),
        ast.NullaryConstructor:
            lambda ctx, e, env: ctx._translate_nullary_constructor(e),
        ast.MatchExpr: lambda ctx, e, env: ctx._translate_match(e, env),
        ast.AnonFn: lambda ctx, e, env: ctx._translate_anon_fn(e, env),
        ast.HandleExpr: lambda ctx, e, env: ctx._translate_handle_expr(e, env),
        ast.ArrayLit: lambda ctx, e, env: ctx._translate_array_lit(e, env),
        ast.IndexExpr: lambda ctx, e, env: ctx._translate_index_expr(e, env),
        ast.AssertExpr: lambda ctx, e, env: ctx._translate_assert(e, env),
        ast.AssumeExpr: lambda ctx, e, env: ctx._translate_assume(),
        ast.ForallExpr: lambda ctx, e, env: ctx._translate_forall(e, env),
        ast.ExistsExpr: lambda ctx, e, env: ctx._translate_exists(e, env),
        ast.OldExpr: lambda ctx, e, env: ctx._translate_old_expr(e),
        ast.NewExpr: lambda ctx, e, env: ctx._translate_new_expr(e),
        # A parser placeholder the check rejects before code generation.
        ast.HoleExpr: _no_translator,
    })
