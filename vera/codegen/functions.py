"""Mixin for function body compilation (Pass 2).

Compiles individual function declarations to WAT text, including
parameter allocation, body translation, and function assembly.
"""

from __future__ import annotations

import functools

from vera import ast
from vera.binding import SYMBOL_PREFIX, body_symbol, source_name, symbol
from vera.obligations.table import ENTRY
from vera.skip import AdtEqNotDerivableError, CodegenInvariantError, CodegenSkip
from vera.monomorphize import mangle_type_name
from vera.slots import type_expr_slot_name
from vera.trap_registry import CHECK_MARKER_RE, signal_instructions
from vera.wasm import WasmContext, WasmSlotEnv
from vera.wasm.helpers import (
    CellNames,
    gc_shadow_push,
    is_gc_pointer_base,
)

#: The instructions code generation emits that open a structured block
#: (an `Exn` handler is a `try_table`, #1936), and the one that starts its
#: next arm.  `tests/test_try_table_block_1936.py` holds both to every
#: function body the corpus and the program generator compile to.
_OPENERS = ("block", "loop", "if", "try_table")
_NEXT_ARM = ("else",)


def _word(line: str) -> str:
    text = line.strip()
    return text.split(None, 1)[0] if text else ""


def checks_after(lines: list[str], at: int) -> bool:
    """Whether a recorded check (a line carrying a check marker,
    :data:`vera.trap_registry.CHECK_MARKER_RE`) stands on the path the value
    of the ``return_call`` at ``lines[at]`` would take out of its function,
    had the call returned (#1849): the rest of its block, then what follows
    each enclosing block's ``end``, skipping the arms it is not in.  Such a
    check is dead, since a ``return_call`` never returns.

    The unreached remainder of the function's epilogue (the ``$gc_sp``
    restore, the result's shadow push and its bare overflow
    ``unreachable``, the decreases restores) carries no marker, so it is
    not a check.  The walk reads WAT one instruction per line, as code
    generation emits a body."""
    depth = 0
    i = at + 1
    while i < len(lines):
        line = lines[i]
        word = _word(line)
        if word.startswith((")", "(")):
            return False  # the function's closing parenthesis
        if word in _NEXT_ARM and depth == 0:
            # The arm the call is in ends here: skip the others to the
            # enclosing block's `end`.
            nested = 0
            i += 1
            while i < len(lines):
                inner = _word(lines[i])
                if inner in _OPENERS:
                    nested += 1
                elif inner == "end":
                    if nested == 0:
                        break
                    nested -= 1
                i += 1
        elif word in _OPENERS:
            depth += 1
        elif word == "end":
            if depth > 0:
                depth -= 1
        elif word in ("return", "return_call", "return_call_indirect") \
                and depth == 0:
            return False
        if CHECK_MARKER_RE.search(line):
            return True
        i += 1
    return False


def dead_check_tail_call(lines: list[str]) -> str | None:
    """The first ``return_call`` of *lines* (one function's WAT) with a
    recorded check after it (:func:`checks_after`), or ``None``."""
    for at, line in enumerate(lines):
        if _word(line) == "return_call" and checks_after(lines, at):
            return line.strip()
    return None



#: The most bytes of a thrown `String` an escaped exception's message
#: quotes; a longer one is cut there and marked with an ellipsis.
_EXN_BOUNDARY_STRING_BYTES = 64

#: The locals the exception boundary uses for a caught payload and the
#: message it builds from it.
_EXN_BOUNDARY_LOCALS = (
    "(local $xb_i64 i64) (local $xb_i32 i32) "
    "(local $xb_ptr i32) (local $xb_len i32) (local $xb_mag i64) "
    "(local $xb_t i64) (local $xb_k i32) (local $xb_n i32) "
    "(local $xb_pos i32) (local $xb_at i32) (local $xb_total i32)"
)


#: How many bytes the cut may back up: a UTF-8 character is at most four
#: bytes, so a cut inside one is at most three bytes past its first.
_EXN_BOUNDARY_BACK_UPS = 3


def _exn_boundary_back_up() -> list[str]:
    """One step of the cut's back-up, run only when the payload is longer
    than the cut (so ``$xb_k`` is inside it): ``$xb_k`` drops by one when
    it is above zero and the byte there is a UTF-8 continuation byte
    (``0x80`` to ``0xBF``)."""
    return [
        "local.get $xb_k", "i32.const 0", "i32.gt_u",
        "local.get $xb_ptr", "local.get $xb_k", "i32.add", "i32.load8_u",
        "i32.const 192", "i32.and", "i32.const 128", "i32.eq", "i32.and",
        "if",
        "  local.get $xb_k", "  i32.const 1", "  i32.sub",
        "  local.set $xb_k",
        "end",
    ]


def _exn_boundary_digits(dst: int) -> list[str]:
    """Write the decimal digits of the u64 in ``$xb_mag`` at ``dst + $xb_n``
    and add their count to ``$xb_n`` — the formatter the exception boundary
    quotes an integer payload with, into scratch that belongs to no heap
    object, so building the message never allocates (#1479).  Divides only
    by the constant 10."""
    return [
        # Count the digits: at least one.
        "local.get $xb_mag", "local.set $xb_t",
        "i32.const 0", "local.set $xb_k",
        "block $xb_counted", "  loop $xb_count",
        "    local.get $xb_k", "    i32.const 1", "    i32.add",
        "    local.set $xb_k",
        "    local.get $xb_t", "    i64.const 10", "    i64.div_u",
        "    local.tee $xb_t", "    i64.eqz", "    br_if $xb_counted",
        "    br $xb_count", "  end", "end",
        # Write them from the last one back.
        "local.get $xb_n", "local.get $xb_k", "i32.add", "local.set $xb_n",
        f"i32.const {dst}", "local.get $xb_n", "i32.add",
        "i32.const 1", "i32.sub", "local.set $xb_pos",
        "local.get $xb_mag", "local.set $xb_t",
        "block $xb_written", "  loop $xb_write",
        "    local.get $xb_pos",
        "    local.get $xb_t", "    i64.const 10", "    i64.rem_u",
        "    i32.wrap_i64", "    i32.const 48", "    i32.add",
        "    i32.store8",
        "    local.get $xb_pos", "    i32.const 1", "    i32.sub",
        "    local.set $xb_pos",
        "    local.get $xb_t", "    i64.const 10", "    i64.div_u",
        "    local.tee $xb_t", "    i64.eqz", "    br_if $xb_written",
        "    br $xb_write", "  end", "end",
    ]


class FunctionCompilationMixin:
    """Methods for compiling function bodies to WAT."""

    def _exn_boundary(
        self, decl: ast.FnDecl, param_parts: list[str], result_part: str,
    ) -> str | None:
        """The export that names an exception escaping *decl* (#1479).

        An entry point whose effect row declares ``Exn<T>`` can let an
        exception leave it, and the engine then reports only that one was
        thrown.  So *decl* is exported through this wrapper instead of
        directly: it calls *decl*, catches every tag the row declares (and
        any other), and signals ``uncaught_exception`` with a message
        naming the exception's type and — for an `Int`, `Nat`, `Byte`,
        `Bool` or `String` payload — the value thrown.  The message is built
        in scratch that belongs to no heap object, so no allocation runs on
        the way to the trap.  Internal calls still reach *decl* itself, so a
        `handle[Exn<T>]` anywhere below the entry point catches as before.
        Returns None when *decl* declares no ``Exn``.
        """
        if not isinstance(decl.effect, ast.EffectSet):
            return None
        tags: list[tuple[str, list[str], str, str]] = []
        for eff in decl.effect.effects:
            if not (isinstance(eff, ast.EffectRef) and eff.name == "Exn"
                    and eff.type_args and len(eff.type_args) == 1):
                continue
            te = eff.type_args[0]
            family = self._family_name_te(te)
            wt = self._type_expr_to_wasm_type(te)
            if not family or wt is None or wt == "unsupported":
                continue
            params = ["i32", "i32"] if wt == "i32_pair" else [wt]
            tag = f"$exn_{mangle_type_name(family)}"
            if any(t[0] == tag for t in tags):
                continue
            # The message names the type as the row spells it — `Exn<Pos>`,
            # not the refinement it resolves to (its bare form) — so the
            # `handle[Exn<T>]` the Fix asks for is one the reader can write.
            tags.append((tag, params, ast.format_type(te),
                         self._family_base_te(te) or family))
            # #1744: the boundary catches the tag, so it declares it, for an
            # entry point that throws nothing itself too.  The boundary is
            # built after the function's merge, once the function compiled.
            self._declare_exn_tag(family, te)
        if not tags:
            return None
        self._needs_trap = True
        name = decl.name
        n_params = sum(part.count("(param ") for part in param_parts)
        result_spec = result_part.strip()
        lines = [f'  (func ${name}$exn_boundary (export "{name}")'
                 + (" " + " ".join(param_parts) if param_parts else "")
                 + result_part,
                 f"    {_EXN_BOUNDARY_LOCALS}"]
        # Each catch lands after its own block's `end` with the payload on
        # the stack; its report leaves the message in $xb_at / $xb_total and
        # branches to the one signal below.  `catch_all` (an exception of a
        # type the row does not declare, which a checked program never
        # throws here) lands after $xb_any with a message of its own.
        any_ptr, any_len = self.string_pool.intern(
            f"An exception escaped `{name}`: no `handle[Exn<T>]` caught it "
            "before the call returned.")
        body: list[str] = ["block $xb_signal", "block $xb_any"]
        for i, (_tag, params, _family, _base) in enumerate(tags):
            body.append(f"block $xb_{i} (result {' '.join(params)})")
        catches = " ".join(
            f"(catch {tag} $xb_{i})" for i, (tag, *_rest) in enumerate(tags))
        body.append(f"try_table {result_spec} {catches} (catch_all $xb_any)"
                    .replace("  ", " "))
        body.extend(f"  local.get {k}" for k in range(n_params))
        body.append(f"  call ${symbol(name)}")
        body.append("end")
        body.append("return")
        for i in reversed(range(len(tags))):
            body.append("end")
            body.extend(self._exn_boundary_report(name, *tags[i][1:]))
            body.append("br $xb_signal")
        body += ["end", f"i32.const {any_ptr}", "local.set $xb_at",
                 f"i32.const {any_len}", "local.set $xb_total", "end"]
        body.extend(signal_instructions(
            "uncaught_exception",
            operands=("local.get $xb_at", "local.get $xb_total")))
        lines.extend(f"    {instr}" for instr in body)
        lines.append("  )")
        return "\n".join(lines)

    def _exn_boundary_report(
        self, name: str, params: list[str], shown: str, base: str,
    ) -> list[str]:
        """With one tag's payload on the stack, leave the message naming it
        escaping *name* in ``$xb_at`` / ``$xb_total``, for the one signal
        :meth:`_exn_boundary` raises.  *shown* is the payload type as the
        effect row spells it; *base*, the type its value is printed as."""
        exn = f"`Exn<{shown}>`"
        stated = (f"An {exn} escaped `{name}`: no `handle[Exn<{shown}>]` "
                  "caught it before the call returned")
        printable = base in ("Int", "Nat", "Byte", "Bool", "String")
        prefix = stated + (", and the value thrown was " if printable else ".")
        ptr, length = self.string_pool.intern(prefix)
        if not printable:
            return ["drop"] * len(params) + [
                f"i32.const {ptr}", "local.set $xb_at",
                f"i32.const {length}", "local.set $xb_total"]
        room = _EXN_BOUNDARY_STRING_BYTES + 8 if base == "String" else 24
        scratch = self.string_pool.reserve(length + room)
        dst = scratch + length
        out: list[str] = []
        if base == "String":
            out += ["local.set $xb_len", "local.set $xb_ptr"]
        elif params == ["i64"]:
            out += ["local.set $xb_i64"]
        else:
            out += ["local.set $xb_i32"]
        out += [f"i32.const {scratch}", f"i32.const {ptr}",
                f"i32.const {length}", "memory.copy",
                "i32.const 0", "local.set $xb_n"]
        if base == "Int":
            out += [
                "local.get $xb_i64", "i64.const 0", "i64.lt_s", "if",
                f"  i32.const {dst}", "  i32.const 45", "  i32.store8",
                "  i64.const 0", "  local.get $xb_i64", "  i64.sub",
                "  local.set $xb_mag", "  i32.const 1", "  local.set $xb_n",
                "else", "  local.get $xb_i64", "  local.set $xb_mag", "end",
                *_exn_boundary_digits(dst),
            ]
        elif base == "Nat":
            out += ["local.get $xb_i64", "local.set $xb_mag",
                    *_exn_boundary_digits(dst)]
        elif base == "Byte":
            out += ["local.get $xb_i32", "i64.extend_i32_u",
                    "local.set $xb_mag", *_exn_boundary_digits(dst)]
        elif base == "Bool":
            true_ptr, true_len = self.string_pool.intern("true")
            false_ptr, false_len = self.string_pool.intern("false")
            out += [
                f"i32.const {dst}", "local.get $xb_i32", "if (result i32)",
                f"  i32.const {true_ptr}", "else", f"  i32.const {false_ptr}",
                "end", "local.get $xb_i32", "if (result i32)",
                f"  i32.const {true_len}", "else", f"  i32.const {false_len}",
                "end", "local.tee $xb_n", "memory.copy",
            ]
        else:  # String: quoted, cut at a fixed length
            cut = _EXN_BOUNDARY_STRING_BYTES
            ellipsis_ptr, ellipsis_len = self.string_pool.intern("…")
            out += [
                f"i32.const {dst}", "i32.const 34", "i32.store8",
                "local.get $xb_len", f"i32.const {cut}", "i32.gt_u",
                "if (result i32)", f"  i32.const {cut}", "else",
                "  local.get $xb_len", "end", "local.set $xb_k",
                # Back the cut up to a character boundary (#1526): while
                # the byte at the cut is a continuation byte (10xxxxxx),
                # cut one earlier.  A UTF-8 character is at most four
                # bytes, so at most three steps: three unrolled
                # conditionals, with no loop to bound.  Reads and writes
                # stay inside the payload and the reserved scratch, and
                # nothing allocates.
                "local.get $xb_len", f"i32.const {cut}", "i32.gt_u", "if",
                *(_exn_boundary_back_up() * _EXN_BOUNDARY_BACK_UPS), "end",
                f"i32.const {dst + 1}", "local.get $xb_ptr",
                "local.get $xb_k", "memory.copy",
                "local.get $xb_k", "i32.const 1", "i32.add",
                "local.set $xb_n",
                "local.get $xb_len", f"i32.const {cut}", "i32.gt_u", "if",
                f"  i32.const {dst}", "  local.get $xb_n", "  i32.add",
                f"  i32.const {ellipsis_ptr}", f"  i32.const {ellipsis_len}",
                "  memory.copy",
                "  local.get $xb_n", f"  i32.const {ellipsis_len}", "  i32.add",
                "  local.set $xb_n", "end",
                f"i32.const {dst}", "local.get $xb_n", "i32.add",
                "i32.const 34", "i32.store8",
                "local.get $xb_n", "i32.const 1", "i32.add",
                "local.set $xb_n",
            ]
        return out + [f"i32.const {scratch}", "local.set $xb_at",
                      f"i32.const {length}", "local.get $xb_n", "i32.add",
                      "local.set $xb_total"]

    def _emit_adt_eq_not_derivable(
        self, ctx: WasmContext, nde: AdtEqNotDerivableError,
        decl: ast.FnDecl,
    ) -> None:
        """Emit the E613 diagnostic for a direct `==` on a non-Eq ADT.

        Shared by the function-body and closure-lift catch sites so the
        user-facing message cannot drift between the two (#773 / PR #870
        review).
        """
        from vera.errors import Diagnostic

        self._harvest_interp_inference_failures(ctx)
        self.diagnostics.append(Diagnostic(
            description=(
                f"Type '{nde.type_name}' does not satisfy ability 'Eq'; "
                f"`==` requires both operands to be Eq."
            ),
            **self._diag_location(
                nde.node if nde.node is not None else decl),
            rationale=(
                "Structural Eq derivation requires every constructor "
                "field to be itself Eq; this type has a field with no "
                "Eq semantics (or an unresolved type argument), so no "
                "equality can be generated."
            ),
            fix=(
                f"Compare Eq-derivable values instead. An ADT derives Eq "
                f"structurally when every constructor field is itself Eq "
                f"— restructure '{nde.type_name}' so its fields are Eq "
                f"primitives or Eq ADTs (Array/Map/handle fields are "
                f"not Eq)."
            ),
            spec_ref='Chapter 9, Section 9.8 "Abilities"',
            severity="error",
            error_code="E613",
        ))

    def _emit_contract_predicate_skip(
        self, ctx: WasmContext, skip: CodegenSkip, decl: ast.FnDecl,
    ) -> None:
        """Emit the E602 warning for a ``CodegenSkip`` in a contract predicate.

        A ``hash`` / ``show`` (or any other unsupported construct) inside a
        ``requires`` / ``ensures`` / refinement guard raises ``CodegenSkip``
        during predicate lowering.  Surface the SAME clean E602 "function
        skipped" warning the body path emits (line ~414), pointing at the
        unsupported node's span, instead of letting the exception escape as a
        Python traceback on a ``check``-green program (#922).
        """
        self._harvest_interp_inference_failures(ctx)
        self._warning(
            skip.node if getattr(skip.node, "span", None) else decl,
            f"Function '{decl.name}' contract predicate contains unsupported "
            f"{type(skip.node).__name__}: {skip.reason} — function skipped.",
            rationale="The WASM backend does not yet support lowering all "
            "Vera expressions to a runtime contract check. This function "
            "will not appear in the compiled output.",
            error_code="E602",
        )

    def _emit_contract_predicate_degradation(
        self, ctx: WasmContext,
        exc: AdtEqNotDerivableError | CodegenSkip,
        decl: ast.FnDecl,
    ) -> None:
        """Dispatch a contract-predicate degradation to its clean diagnostic.

        An ``AdtEqNotDerivableError`` (a non-Eq composite ``==``) becomes the
        E613 the body / closure / postcondition paths emit; a ``CodegenSkip``
        (an unsupported ``hash`` / ``show`` / …) becomes the E602 the body path
        emits.  Shared by every contract-predicate catch site — precondition,
        refinement-parameter guard, and postcondition — so a user program can
        NEVER surface a Python traceback from a contract predicate (#922,
        contract §516 / §522 / §589).
        """
        if isinstance(exc, AdtEqNotDerivableError):
            self._emit_adt_eq_not_derivable(ctx, exc, decl)
        else:
            self._emit_contract_predicate_skip(ctx, exc, decl)

    def _lift_closures_or_drop(
        self, ctx: WasmContext, decl: ast.FnDecl,
    ) -> bool:
        """Lift *ctx*'s pending closures; True means drop the function.

        The ONE degradation net around ``_lift_pending_closures``, driven
        TWICE per function (#1245): once after the body, once after
        ``_compile_postconditions`` — which lowers the refined-RETURN guard,
        a tuple return's component guards and every ``ensures(...)``
        predicate, any of which may construct a closure that registers on
        ``ctx`` only at that point.  Both passes need the identical
        treatment of a failed lift, so the handling lives here rather than
        being written out twice.

        If any closure body failed to compile, the enclosing fn is dropped
        rather than emitting a module with a ``call_indirect`` to a missing
        function-table entry — closes #636.  The closure body's own
        diagnostics (E615 from interpolation failures, generic E602 from
        translation failures) were already emitted by
        ``_compile_lifted_closure``'s harvest; a specific E602 is added here
        noting that the parent is being dropped *because* of the closure
        failure, so the user can correlate the cause with the effect.
        """
        try:
            closure_failed = self._lift_pending_closures(ctx)
        except (AdtEqNotDerivableError, CodegenSkip) as exc:
            # #773 / PR #870 review: a direct `==` on a non-Eq-derivable ADT
            # inside a CLOSURE body — same clean E613 as the function-body
            # catch (a user error, not a compiler bug).  MUST precede the
            # parent CodegenInvariantError catch below (subclass).
            # #922: also degrade a `CodegenSkip` (an unsupported `hash`/`show`
            # inside a closure) to a clean E602 rather than an uncaught
            # traceback, via the shared contract-predicate dispatcher.
            # #1185 (PR #1192 review): record the failed lift here too — an
            # escape from `_lift_pending_closures` leaves `_closure_table`
            # empty exactly as the rolled-back `closure_failed` path below
            # does, so the orphan-carrier blame chain must be able to select
            # THIS function as the [E602] root; without the record, the
            # carrier's [E620] falls back to the no-closure-in-program
            # wording, which is false for this shape.  No check-green
            # program reaches this branch today (a closure-body skip is
            # caught inside `_compile_lifted_closure`, and non-Eq `==` is
            # E243-gated in body and refinement position since #928) — it
            # is the defensive sibling of the append below, pinned by the
            # stubbed-lift regression in
            # tests/test_codegen_orphan_call_indirect_1185.py.
            self._closure_lift_skips.append(symbol(decl.name))
            self._emit_contract_predicate_degradation(ctx, exc, decl)
            return True
        except CodegenInvariantError as inv:  # #657: a closure-body invariant
            # violation (a codegen bug) propagates out of
            # `_compile_lifted_closure` to here and surfaces as ONE [E699] for
            # the whole function — NOT the [E602] "closure skipped" warning
            # below, which is reserved for a user-facing unsupported-construct
            # skip.  Swallowing it in the closure helper (its previous
            # behaviour) mixed the compiler-bug and user-skip signals: the
            # helper emitted [E699] AND returned None, so this path then also
            # emitted [E602].  Covered by tests/test_codegen_invariant_e699.py.
            # #1185 (PR #1192 review, outside-diff): record the failed lift
            # on THIS route too — the [E699] is an error, but the module is
            # still assembled (compilation degrades, it does not abort), so
            # the orphan-carrier blame chain runs and must be able to name
            # this function as the root instead of falling back to the
            # false no-closure-in-program wording.  Pinned by the
            # `invariant_error` leg of the stubbed-lift regression in
            # tests/test_codegen_orphan_call_indirect_1185.py.
            self._closure_lift_skips.append(symbol(decl.name))
            self._harvest_interp_inference_failures(ctx)
            self._error(
                inv.node if inv.node is not None else decl,
                f"Internal compiler error while compiling '{decl.name}': "
                f"{inv.msg}",
                rationale="This is a codegen invariant violation — the type "
                "checker should have rejected the input before it reached this "
                "point.  Please file a bug report with the offending program.",
                error_code="E699",
            )
            return True
        if closure_failed:
            # #1185: record the rolled-back lift.  A lift that rolls back
            # is what leaves `_closure_table` empty, and an empty table
            # orphans every `call_indirect` elsewhere in the module — the
            # drop-propagation pass blames this function for those
            # carriers, so the user gets one root cause, not two.
            self._closure_lift_skips.append(symbol(decl.name))
            self._warning(
                decl,
                f"Function '{decl.name}' contains a closure whose "
                f"body failed to compile — skipped to avoid emitting "
                f"an invalid module.",
                rationale="A closure body inside this function failed "
                "to translate (see preceding diagnostics for the "
                "specific cause). The closure was dropped from the "
                "function table; the enclosing function references it "
                "via call_indirect, which would fail at WASM "
                "validation. Dropping the enclosing function lets the "
                "build complete with diagnostics only, no invalid "
                "module emission.",
                error_code="E602",
            )
            return True
        return False

    def _compile_fn(
        self, decl: ast.FnDecl, *, export: bool = True,
        imported: bool = False,
        where_scope: frozenset[str] = frozenset(),
    ) -> str | None:
        """Compile a single function to WAT.

        Returns the WAT function string, or None if not compilable
        (with a warning diagnostic).

        *where_scope* (#1299) is the ``where``-helper names lexically in
        scope in *decl*'s body; with the namespace this compile is running
        under it decides which bare names the emitted body may treat as
        denoting a user declaration.  See ``_scoped_fn_names``.

        *imported* is True when *decl* is an imported module body compiled into
        this flat WASM module (Pass 2.5).  Its nodes are typed in the one
        table keyed by node identity (#1679), which tells a module's node
        from the entry's whatever their spans, so an imported body reads it
        as a same-file body does.
        """
        # #851 — diagnostics emitted while compiling a prelude-injected
        # function (or a mono clone of one — the mangler's `base$Types`
        # names strip back to a prelude base) must resolve their spans
        # against the prelude buffer, not the user's file.  Every
        # `_compile_fn` entry overwrites the flag, so it is always
        # current for the function whose diagnostics are being emitted;
        # the Pass-2 loops in `compile_program` reset it when done.
        self._in_prelude_fn = (
            decl.name.split("$")[0] in self._prelude_fn_names
        )
        # #1549: and the declaration being compiled, which every diagnostic
        # emitted from here on is keyed by (`_warning` / `_error`), so the
        # template-warning suppression in `compile_program` asks which
        # function a diagnostic is about, never which lines it sits on.
        self._compiling_fn_key: str | None = decl.name

        # Check if function is compilable
        if not self._is_compilable(decl):
            return None

        # Build effect_ops mapping for State<T> and Exn<E> operations.
        # Composite type args (`Tuple<Int, Int>`, `Option<Int>`) are routed
        # through the injective `mangle_type_name` escaper (#775/#914 B) so
        # the `state_*`/`exn_*` WAT identifiers stay legal — raw `<`, `>`,
        # `,`, ` ` are illegal in a WAT identifier.  Shadowing is NOT
        # filtered into these registries (#1284): they record which cell
        # each op name reaches, and whether a given call site IS the op is
        # asked at that site, through `_bare_call_denotes_op`.  Withholding
        # the entry here answered both questions with one table and made the
        # second answer unavailable — `State.get(())` in a function that
        # also declares `fn get` compiled to `call $vera.get` and failed to
        # link.
        effect_ops: dict[str, tuple[str, bool]] = {}
        effect_op_cells: dict[str, CellNames] = {}
        # #1285: cell family -> getter import, for `new(State<T>)`.
        state_getters: dict[str, str] = {}
        if isinstance(decl.effect, ast.EffectSet):
            # SOURCE ORDER, first wins — the checker's rule for a bare op
            # (spec §7.4) and for its type arguments, so the two agree on
            # which cell a bare `get`/`put` names.  A row may legitimately
            # carry two instantiations of one effect (§7.3.3:
            # `effects(<State<Int>, State<Bool>>)` is two independent
            # cells); this loop used to let the LAST one overwrite the
            # first, emitting `state_get_Bool` (i32) where the checker had
            # typed the call `Int` (i64) — invalid WASM from a check-green
            # program.  Every assignment below is therefore guarded on the
            # op name not already being mapped.
            for eff in decl.effect.effects:
                if (isinstance(eff, ast.EffectRef) and eff.name == "State"
                        and eff.type_args and len(eff.type_args) == 1):
                    # The alias-OPAQUE source spelling, kept for exactly one
                    # role: the nameability gate.
                    type_name = type_expr_slot_name(eff.type_args[0])
                    if type_name:
                        # The import NAME keys on the resolved cell FAMILY
                        # (the family the handler lowering names, #1205
                        # / #1209).
                        # IDENTITY names the import; REPRESENTATION is
                        # recorded beside it so a `put` call site can
                        # pick its #1203 write guard without slicing
                        # the family back out of the mangled name
                        # (#1218).
                        cell = CellNames(
                            family=self._family_name_te(eff.type_args[0]),
                            base=self._family_base_te(eff.type_args[0]),
                            type_expr=eff.type_args[0],
                        )
                        mangled = mangle_type_name(cell.family)
                        # #1285: the family-keyed getter, recorded for EVERY
                        # State in the row rather than only the first.  A
                        # `new(State<T>)` in a postcondition names its family
                        # the way `old(State<T>)` does, so it reads this
                        # table; the name-keyed `effect_ops["get"]` beside it
                        # stays source-order-first-wins, which is the right
                        # rule for a bare `get(())` that names no family and
                        # the wrong one for a contract that does.
                        state_getters.setdefault(
                            cell.family, f"$vera.state_get_{mangled}")
                        if "get" not in effect_ops:
                            effect_ops["get"] = (
                                f"$vera.state_get_{mangled}", False
                            )
                            effect_op_cells["get"] = cell
                        if "put" not in effect_ops:
                            effect_ops["put"] = (
                                f"$vera.state_put_{mangled}", True
                            )
                            effect_op_cells["put"] = cell
                elif (isinstance(eff, ast.EffectRef) and eff.name == "Exn"
                        and eff.type_args and len(eff.type_args) == 1):
                    type_name = type_expr_slot_name(eff.type_args[0])
                    if type_name and "throw" not in effect_ops:
                        # The tag name resolves like the State import
                        # family (matching `_check_exn_type`, #1205/#1209).
                        # IDENTITY names the tag; REPRESENTATION rides
                        # beside it in `effect_op_cells` exactly as the
                        # State pair above (#1218), because the throw call
                        # site is a WRITE boundary and needs the payload's
                        # width: `throw(5)` into `Exn<{ @Byte | … }>` put an
                        # `i64.const` under an i32 tag and the module failed
                        # WASM validation (#1269).
                        # The payload's TYPE EXPRESSION rides along (#1268):
                        # the throw call site guards a refined payload by
                        # lowering its predicate, which neither name carries.
                        exn_cell = CellNames(
                            family=self._family_name_te(eff.type_args[0]),
                            base=self._family_base_te(eff.type_args[0]),
                            type_expr=eff.type_args[0],
                        )
                        effect_ops["throw"] = (
                            f"$exn_{mangle_type_name(exn_cell.family)}",
                            False,
                        )
                        effect_op_cells["throw"] = exn_cell

        # #1436: the by-name projections, scoped to the namespace whose
        # body is compiling.  Flattening `_adt_layouts` across every
        # namespace let one namespace's declaration answer for another's.
        ctor_layouts, ctor_to_adt, ns_tp_indices = (
            self._namespace_ctor_projection())
        # #1253/#1316: the NAMESPACE's data types, not every layout this
        # compilation registered.  `_adt_layouts` is one map across every
        # absorbed namespace; `_alias_env.data_types` is the set
        # `_adt_members_in_scope` scoped to the module (or the prelude) whose
        # declaration is compiling, which is what the checker saw.  Handing
        # the wasm layer the flat map made its `base in _adt_type_names`
        # tests answer over a larger set than `naming._resolve_named` does.
        adt_type_names = set(self._alias_env.data_types)

        ctx = WasmContext(
            self.string_pool,
            # #1479: one record for the whole module, read back from its text.
            checks=self._emitted_checks,
            # #1695: the one obligation table every guard site reads.
            obligations=self._obligations,
            effect_ops=effect_ops,
            effect_op_cells=effect_op_cells,
            state_getters=state_getters,
            ctor_layouts=ctor_layouts,
            # #1414: the LIVE nested map, not a copy of it — the flat
            # `ctor_layouts` above is already derived from it, and a
            # third copy is one more thing to drift (PR #1419 review).
            adt_ctor_layouts=self._adt_layouts,
            adt_type_names=adt_type_names,
            value_data_types=self._value_data_type_names(),
            adt_ctor_tp_indices=self._adt_ctor_tp_indices,
            generic_fn_info=getattr(self, "_generic_fn_info", None),
            ctor_to_adt=ctor_to_adt,
            known_fns=set(self._fn_sigs.keys()),
            # #1299: the ownership predicate's table is the LEXICAL one —
            # `known_fns` above stays flat for the guard rail, which asks
            # whether a resolved target has a symbol, not whose name it is.
            scoped_fns=self._scoped_fn_names(where_scope, decl.name),
            # #1436: the namespace-scoped table, not the flat one —
            # a generic entry declaration otherwise reached a module's
            # structural-Eq through this map alone.
            ctor_adt_tp_indices=ns_tp_indices,
            adt_tp_counts=getattr(self, "_adt_tp_counts", None),
            adt_tp_param_names=getattr(self, "_adt_tp_param_names", None),
            fn_display_names=self._fn_display_names,
        )
        # #773 / PR #870 review: the direct `==` path checks structural-Eq
        # derivability through the SAME gate the generic constraint path uses.
        ctx.set_adt_eq_derivable(self._adt_satisfies_eq)
        # #932: share the truncated→full constrained-var name map so the direct
        # `==` path inside a generic clone body resolves a truncated slot type
        # (`List<List>`) on its fully-nested name for the derivability decision.
        # The functions' return widths, a `@Unit` return held as None: a
        # call in tail position is lowered to `return_call` only where its
        # callee's return width is the caller's (`CallsMixin._translate_call`).
        # Whether a call leaves a value is its checked type's question
        # (`_is_void_expr`), not this map's.
        fn_ret_types: dict[str, str | None] = {}
        for fn_name, (_, ret_wt) in self._fn_sigs.items():
            if ret_wt != "unsupported":
                fn_ret_types[fn_name] = ret_wt
        ctx.set_fn_ret_types(fn_ret_types)
        # #614: full Vera return-type expressions, paired with the WAT-
        # types above; `_is_byte_expr` reads a call's declared `@Byte`
        # return from them.
        ctx.set_fn_ret_type_exprs(self._fn_ret_type_exprs)
        # #798: the checker's types by node identity, for the integer-overflow
        # guard's Int/Nat operand classifier (kept in lockstep with the
        # verifier), and #820 its targets, for the narrowing guards'
        # per-component target recovery: one table for every body (#1679).
        ctx.set_expr_semantic_types(self._expr_semantic_types)
        ctx.set_expr_target_types(self._expr_target_types)
        ctx.set_built_types(self._built_types)
        ctx.set_call_targets(self._typed.call_targets)
        ctx.set_typed_program(self._typed)
        # #865: per-parameter concrete-@Byte flags for the call-site
        # int-literal → i32.const coercion.
        ctx.set_fn_byte_params(self._fn_byte_params)
        # Provide the naming environment so closures can resolve FnType
        # return types.  One value, so the alias bodies and their parameter
        # lists cannot be handed over half-updated (#1184 / #1208).
        ctx.set_alias_env(self._alias_env)
        # #1268: the §2.6.5 predicate lowering, bound to THIS context, for
        # the boundaries the context discovers mid-expression (a `throw`
        # payload).  Installed here rather than passed per call so the two
        # halves of a guard — representation and lowering — cannot be paired
        # with different contexts.
        ctx.set_refinement_guard_emitter(
            functools.partial(self._emit_boundary_refinement_guard, ctx),
        )
        ctx.set_closure_id_start(self._next_closure_id)
        ctx.set_closure_sigs(self._closure_sigs)
        env = WasmSlotEnv()

        # Allocate parameters and track pointer params for GC prologue
        param_parts: list[str] = []
        gc_pointer_params: list[int] = []
        # #746: refined params get a runtime predicate guard at entry (the
        # value's local + its type expr), emitted *before* the preconditions
        # (a `requires(...)` may depend on the refined invariant — see the
        # emission site below).
        refined_param_checks: list[tuple[int, ast.TypeExpr]] = []
        # #746 PR-review: a tuple param whose *components* are refined / @Nat
        # carries no top-level refinement, so it needs per-component boundary
        # guards (the FFI gap the projection-fact assumption opened — see
        # `_emit_component_refinement_guards`).  Collected alongside the
        # directly-refined params and emitted in the same pre-body block.
        component_param_checks: list[tuple[int, ast.TypeExpr]] = []
        #: `(ptr-or-handle local, len local, declared type)` per carrier
        #: param whose elements codegen guards at entry (#1430).  The len is
        #: None for a `Map` or `Set`, whose single i32 is a HANDLE the guard
        #: projects to a sequence rather than a pointer it can walk.
        element_param_checks: list[tuple[int, int | None, ast.TypeExpr]] = []
        for i, param_te in enumerate(decl.params):
            wt = self._type_expr_to_wasm_type(param_te)
            if wt is None:
                # Unit parameter — skipped in the WASM signature (zero-size).
                # A `@Unit` refinement is codegen-UNguardable: its binder is
                # erased, so there is no local to check a boundary predicate
                # against.  `_refinement_guard_parts` returns None for a `@Unit`
                # base and the verifier records such a narrowing
                # `tier3_unguarded` (an honest E506, not a claimed guard), so
                # there is nothing to emit here.  Fail loud rather than silently
                # drop a declared boundary invariant should a future change ever
                # make a `@Unit` param carry guard parts (CR 8afb51a/e6f17b7).
                if self._refinement_guard_parts(param_te) is not None:
                    raise ValueError(  # pragma: no cover — invariant guard
                        f"refined @Unit parameter in '{decl.name}' carries "
                        "runtime guard parts but has no WASM local to check "
                        "them against; a @Unit refinement must be recorded "
                        "tier3_unguarded, not guarded"
                    )
                continue
            if wt == "unsupported":
                self._warning(
                    decl,
                    f"Function '{decl.name}' has unsupported parameter type.",
                    rationale="Only Int, Nat, Float64, Bool, and Unit types "
                    "are compilable in the current WASM backend.",
                    error_code="E600",
                )
                return None
            if wt == "i32_pair":
                # String/Array types use two consecutive i32 params (ptr, len)
                ptr_idx = ctx.alloc_param()
                len_idx = ctx.alloc_param()
                param_parts.append(f"(param $p{i}_ptr i32)")
                param_parts.append(f"(param $p{i}_len i32)")
                type_name = self._type_expr_to_slot_name(param_te)
                if type_name:
                    env = env.push(type_name, ptr_idx)
                if self._refinement_guard_parts(param_te) is not None:
                    refined_param_checks.append((ptr_idx, param_te))
                # #1430: an `Array<Refined>` parameter carries no top-level
                # refinement and is not a tuple, so neither guard above
                # reaches its ELEMENTS — and the verifier assumes them under
                # R1.  The length half is what makes the guard possible, and
                # it is already in hand here.
                if self._element_guard_parts(param_te):
                    element_param_checks.append((ptr_idx, len_idx, param_te))
                gc_pointer_params.append(ptr_idx)
                continue
            local_idx = ctx.alloc_param()
            param_parts.append(f"(param $p{i} {wt})")
            # Push into slot environment
            type_name = self._type_expr_to_slot_name(param_te)
            if type_name:
                env = env.push(type_name, local_idx)
            if self._refinement_guard_parts(param_te) is not None:
                refined_param_checks.append((local_idx, param_te))
            # Component guards for a tuple param (heap pointer, wt == "i32") OR a
            # refinement OVER a tuple (`{ @Tuple<PosInt, Int> | P }`) —
            # `_resolve_tuple_type` unwraps both.  A refinement-over-tuple gets
            # BOTH its top-level guard (above) and per-component guards; an
            # ordinary ADT / closure param resolves to None and is skipped (CR
            # PR-review).
            if self._resolve_tuple_type(param_te) is not None:
                component_param_checks.append((local_idx, param_te))
            # Track i32 pointer params.  `is_gc_pointer_base` over the
            # formal's REPRESENTATION base (#1255) — the closure path's
            # twin, and the slot name pushed above is deliberately NOT the
            # input: that one is the syntactic head (it has to be, it keys
            # the binding table), which classified a refined or aliased
            # `@Byte` formal as a heap pointer.
            # #1430: a `Map` or `Set` formal is one i32 handle, so its
            # elements are reached by projecting it — the guard calls
            # `map_values` and walks the pair that comes back, which is why
            # the len half is None here where an array's is a real local.
            if self._element_guard_parts(param_te):
                element_param_checks.append((local_idx, None, param_te))
            if wt == "i32" and is_gc_pointer_base(
                self._family_base_te(param_te)
            ):
                gc_pointer_params.append(local_idx)

        # Return type
        ret_wt = self._type_expr_to_wasm_type(decl.return_type)
        if ret_wt == "unsupported":
            self._warning(
                decl,
                f"Function '{decl.name}' has unsupported return type.",
                rationale="Only Int, Nat, Bool, and Unit types are "
                "compilable in the current WASM backend.",
                error_code="E601",
            )
            return None
        if ret_wt == "i32_pair":
            result_part = " (result i32 i32)"
        elif ret_wt:
            result_part = f" (result {ret_wt})"
        else:
            result_part = ""

        # Judge every handle[State<T>] / handle[Exn<E>] the function lowers.
        # #1210: a handler naming a cell or payload type the backend cannot
        # compile drops the function here with its own [E607] / [E612], the
        # same verdict the declared-effect gate reaches.  The walk covers the
        # contract predicates and the signature's refinement predicates too:
        # they are lowered code, so a handler in one is emitted like any
        # other, and it reaches each closure's signature, whose guard
        # predicates' derivation reports E618.  It declares nothing: each
        # emitter records the cells, tags and host imports it uses on `ctx`,
        # merged below with the module's (#735, #1744).
        if not self._scan_body_for_state_handlers(decl.body, decl):
            return None

        # #758/#983: the return leaves that narrow into a bare `@Nat` return,
        # each guarded inline at its leaf (`_guard_nat_return_leaf`, by the
        # table's `nat_bind` row of the return), and the leaves left
        # unguarded, for the record a reconciliation reads.  Alias-aware via
        # `_boundary_base` (#1256); a refined `@Nat` return is the refinement
        # boundary's.
        if (decl.body is not None
                and ctx._boundary_base(decl.return_type) == "Nat"
                and self._refinement_guard_parts(decl.return_type) is None):
            ctx._collect_narrowing_return_leaves(decl.body)
            self._record_unguarded_return_leaves(ctx)

        # #517, #1849: which calls leave by `return_call` is the table's one
        # rule (`ObligationTable.tail_calls`): a call in tail position after
        # which no check runs, so none stands at the call (a `@Nat` return
        # leaf's sign guard, a composite coercion's walk) and the function
        # runs none after its body (a postcondition, a refined return).
        # `_translate_call` (`vera/wasm/calls.py`) emits the `return_call`
        # where the callee's WASM return type is the caller's, and the
        # tripwire below (`dead_check_tail_call`) refuses a check found
        # after one.
        # #1851: a function the table splits compiles as an entry and a
        # body (assembled below); its self calls that leave by
        # `return_call` transfer to the body.
        split = ctx.obligations.is_split(decl)
        ctx.set_tail_call_context(
            ctx.obligations.tail_calls(decl),
            self_ret_wt=ret_wt,
            split_name=decl.name if split else None,
        )

        # Compile precondition checks + refinement-parameter entry guards.
        #
        # #922: BOTH the precondition (`_compile_preconditions`) and the
        # refinement-guard (`_emit_refinement_check` /
        # `_emit_component_refinement_guards`) lower a contract-position
        # predicate via `translate_expr`, so a non-Eq composite `==` raises
        # `AdtEqNotDerivableError` and an unsupported `hash`/`show` raises
        # `CodegenSkip` — exactly as the body / closure / postcondition paths do.
        # These sites sat OUTSIDE any degradation try/except, so the exception
        # escaped uncaught (a Python traceback on a `check`-green program).
        # Wrap them in the SAME `(AdtEqNotDerivableError, CodegenSkip)`
        # degradation the postcondition path uses: an `AdtEqNotDerivableError`
        # becomes a clean E613, a `CodegenSkip` a clean E602, and the function
        # is dropped.  A `requires(...)` may *assume* the refined parameters'
        # invariants, so it runs after the refinement guards emitted below (the
        # call stays here so its ctx side effects are unchanged; only the
        # emitted-instruction order is reversed).
        try:
            precond_instrs = self._compile_preconditions(ctx, decl, env)

            # #746: refined parameters carry a runtime predicate guard at
            # entry — a refinement is the parameter's *type* invariant, so an
            # untrusted (incl. FFI/public) caller passing a violating value traps
            # via $vera.contract_fail rather than the function relying on an
            # invariant the value never established.  Emitted *before* the
            # explicit preconditions: a `requires(...)` may itself depend on the
            # invariant (e.g. `requires(10 / @NonZero.0 > 0)` would trap on the
            # division before the guard could report the boundary violation), so
            # the guard must establish the refinement first.
            refine_guard_instrs: list[str] = []
            # #746 PR-review: per-component boundary guards for tuple params — a
            # `Tuple<PosInt, Int>` carries no top-level refinement, so an FFI
            # caller passing a refinement-violating component would otherwise
            # slip past the callee's entry checks (the verifier *assumes* the
            # component holds).  Emitted BEFORE the top-level refined guard
            # below: a refinement OVER a tuple (`{ @Tuple<PosInt, Int> | P }`)
            # has P potentially read the components, so the components must be
            # established first (CR PR-review).
            for value_local, param_te in component_param_checks:
                refine_guard_instrs.extend(
                    self._emit_component_refinement_guards(
                        ctx, ast.format_fn_signature(decl), param_te,
                        value_local, env, "parameter"))

            # #1430: element-wise entry guards for `Array<Refined>` params.
            # This is what backs the R1 element assumption at a CALL ARGUMENT
            # boundary — the caller's obligation may be undecided, and the
            # callee still may not read an element the refinement forbids.
            for ptr_local, len_local, param_te in element_param_checks:
                refine_guard_instrs.extend(
                    self._emit_element_guards(
                        ctx, ast.format_fn_signature(decl), param_te,
                        ptr_local, len_local, env, "parameter"))

            for value_local, param_te in refined_param_checks:
                parts = self._refinement_guard_parts(param_te)
                if parts is None:  # pragma: no cover — collected only when not None
                    continue
                predicate, base_name = parts
                msg = self._format_refinement_message(
                    decl, param_te, "parameter")
                guard = self._emit_refinement_check(
                    ctx, predicate, base_name, value_local, msg, env,
                    row=ctx._row(param_te, "refine_bind", evaluation=ENTRY),
                    at=param_te)
                if guard is not None:
                    refine_guard_instrs.extend(guard)
        except (AdtEqNotDerivableError, CodegenSkip) as exc:
            self._emit_contract_predicate_degradation(ctx, exc, decl)
            return None
        except CodegenInvariantError as inv:  # #939: complete the #922 net.
            # A `@T.n` read in a `requires(...)` clause of a generic
            # instantiated at Unit hits the dangling-slot invariant in
            # `_translate_slot_ref`; pre-#939 this precond `try` caught only
            # `(AdtEqNotDerivableError, CodegenSkip)`, so it escaped `_compile_fn`
            # as a raw traceback on a `check`-green program.  Mirror the body /
            # closure / postcondition paths: surface ONE loud [E699] (a compiler
            # bug — E206 should have rejected it at check).  MUST follow the
            # `(AdtEqNotDerivableError, CodegenSkip)` catch above (subclass).
            # Covered by tests/test_codegen_invariant_e699.py.
            self._harvest_interp_inference_failures(ctx)
            self._error(
                inv.node if inv.node is not None else decl,
                f"Internal compiler error while compiling '{decl.name}': "
                f"{inv.msg}",
                rationale="This is a codegen invariant violation — the type "
                "checker should have rejected the input before it reached this "
                "point.  Please file a bug report with the offending program.",
                error_code="E699",
            )
            return None

        pre_instrs = refine_guard_instrs + precond_instrs

        # #1172: the runtime decreases guard.  The entry sequence saves
        # this function's chain state, evaluates the measure components,
        # traps (via $vera.contract_fail) when a live previous activation's
        # measure fails to lexicographically decrease while staying
        # non-negative, and records the new baseline; the restores are
        # emitted at the function's exit (after the postconditions,
        # below).  Placed after the preconditions: the measure may rely
        # on the invariants requires() establishes (e.g. a division), and
        # spec §5.6.1(1) has the measure evaluated at entry over the
        # parameters, which the body cannot mutate.
        try:
            (dec_head_instrs, dec_entry_instrs, dec_restore_instrs,
             dec_self_tail) = self._compile_decreases_entry(ctx, decl, env)
        except (AdtEqNotDerivableError, CodegenSkip) as exc:
            # The measure is a contract predicate: degrade through the
            # same net as the pre/postcondition paths — a check-green
            # program must never surface a raw traceback (#922).
            self._emit_contract_predicate_degradation(ctx, exc, decl)
            return None
        except CodegenInvariantError as inv:
            # Mirror the precondition net's #939 arm: one loud [E699].
            self._harvest_interp_inference_failures(ctx)
            self._error(
                inv.node if inv.node is not None else decl,
                f"Internal compiler error while compiling '{decl.name}': "
                f"{inv.msg}",
                rationale="This is a codegen invariant violation — the type "
                "checker should have rejected the input before it reached "
                "this point.  Please file a bug report with the offending "
                "program.",
                error_code="E699",
            )
            return None
        # #1883: the head reads the flag a self-tail hop leaves for this
        # entry before anything (a precondition's call) can re-enter.
        pre_instrs = dec_head_instrs + pre_instrs + dec_entry_instrs

        # Snapshot old state for postcondition old() references.  This call
        # sits OUTSIDE the body's CodegenSkip net (round-7 review, F2: a
        # raise from the snapshot's family resolution escaped as a crash on
        # a check-green program), so it carries its own — kept as
        # defence-in-depth now that `_family_name_te` is total (#1209), for
        # the same reason the boundary had a net at all: nothing else here
        # would degrade a skip to a diagnostic.
        try:
            snapshot_instrs = self._snapshot_old_state(ctx, decl)
        except CodegenInvariantError as inv:  # PR #1283 review
            # The arm this boundary was missing.  `state_type_arg` raises
            # `CodegenInvariantError`, not `CodegenSkip`, for an `old(E)`
            # whose `E` is not `State<T>`.  The checker refuses an `old()` or
            # `new()` of an effect with no state (E189, #1862), so no program
            # reaches this raise from source; `ensures(old(IO))` did, while
            # the checker typed `old(IO)` as `UnknownType`, and the arm stays
            # as the boundary's defence in depth, which
            # `test_codegen_invariant_e699.py` reaches by injecting the
            # raise.  A `CodegenSkip`-only net let it escape `_compile_fn` as
            # a raw traceback: exactly the #939 gap, one boundary over.  Mirrors
            # the precondition and `decreases` arms above — one loud [E699],
            # attributed as a compiler bug.  MUST precede the `CodegenSkip`
            # catch below only if it were a subclass; it is not, so order is
            # free and this reads in raise-severity order.
            self._harvest_interp_inference_failures(ctx)
            self._error(
                inv.node if inv.node is not None else decl,
                f"Internal compiler error while compiling '{decl.name}': "
                f"{inv.msg}",
                rationale="This is a codegen invariant violation — the type "
                "checker should have rejected the input before it reached "
                "this point.  Please file a bug report with the offending "
                "program.",
                error_code="E699",
            )
            return None
        except CodegenSkip as skip:
            self._harvest_interp_inference_failures(ctx)
            self._warning(
                skip.node if getattr(skip.node, "span", None) else decl,
                f"Function '{decl.name}' postcondition old(State<T>) "
                f"snapshot contains unsupported "
                f"{type(skip.node).__name__}: {skip.reason} — function "
                f"skipped.",
                rationale="The WASM backend could not resolve the "
                "old-state snapshot's State<T> family. This function "
                "will not appear in the compiled output.",
                error_code="E602",
            )
            return None

        # Compile body.
        #
        # Two failure modes are handled here:
        #
        # 1. ``CodegenSkip`` — a translator hit an AST shape it
        #    recognises but doesn't yet support.  We attach the
        #    unsupported-node's span to the [E602] diagnostic so the
        #    user sees exactly which expression we couldn't compile,
        #    rather than just "function 'foo' has an unsupported
        #    expression somewhere".  This is the #626 Layer 3 path:
        #    new translator code raises ``CodegenSkip``; old translator
        #    code still returns None and falls through to the legacy
        #    branch below.  See vera/skip.py.
        # 2. ``body_instrs is None`` — legacy silent-skip return.
        #    Pre-#626-Layer-3 every unsupported shape went this way.
        #    The audit-and-convert pass (Phase 3, tracked in #657) is
        #    migrating these sites to ``raise CodegenSkip``; until
        #    that's complete this branch stays as the catch-all.
        # #1212: a `@Byte` return's literal arms need no marking: a literal
        # lowers at its checked type's width, and a join's at the join's
        # (#1525).
        try:
            body_instrs = ctx.translate_block(decl.body, env)
        except CodegenSkip as skip:
            # #626 Layer 3 — structured skip with node-level span.
            self._harvest_interp_inference_failures(ctx)
            self._warning(
                skip.node if getattr(skip.node, "span", None) else decl,
                f"Function '{decl.name}' body contains unsupported "
                f"{type(skip.node).__name__}: {skip.reason} — "
                f"function skipped.",
                rationale="The WASM backend does not yet support all "
                "Vera expression types. This function will not appear "
                "in the compiled output.",
                error_code="E602",
            )
            return None
        except RecursionError:
            # #933 belt-and-suspenders: the structural derived-helper
            # generators (show/hash/eq) bound their DISTINCT-type descent on
            # `DERIVED_HELPER_DEPTH_CAP` (see vera/skip.py), which fires on a
            # non-uniform ADT like `Box<Box<T>>` long before the interpreter's
            # recursion limit.  This catch is the last-resort backstop for a
            # future generator whose per-level frame cost outruns that cap: a
            # check-green program must NEVER surface a raw Python traceback
            # (DESIGN.md principle 1).  Degrade to the same clean [E602] skip a
            # structurally-unsupported body already takes — the function is
            # dropped with a loud diagnostic, not a crash.
            self._harvest_interp_inference_failures(ctx)
            self._warning(
                decl,
                f"Function '{decl.name}' body exceeded the codegen recursion "
                f"bound (a deeply / non-uniformly recursive type) — "
                f"function skipped.",
                rationale="Rendering / comparing a polymorphically-recursive "
                "type (e.g. `Box<T>` with a `Box<Box<T>>` field) would expand "
                "without bound at compile time. This function will not appear "
                "in the compiled output.",
                error_code="E602",
            )
            return None
        except AdtEqNotDerivableError as nde:
            # #773 / PR #870 review: a direct `==` on an ADT whose Eq is not
            # structurally derivable — a USER error, not a compiler bug.
            # Surface the same E613 the generic constraint path emits, with
            # the comparison's own span.  MUST precede the parent
            # CodegenInvariantError catch below (subclass).
            self._emit_adt_eq_not_derivable(ctx, nde, decl)
            return None
        except CodegenInvariantError as inv:  # #657: reachable — operators.py / closures.py raise this for type-check-impossible states; covered by tests/test_codegen_invariant_e699.py.
            # #626 Layer 3 — compiler bug, not a user error.  Surface
            # as [E699] at severity="error" so `vera compile` exits
            # non-zero — these should never fire in production; if
            # you see one, file a bug, and don't let CI mask it as a
            # warning.
            #
            # Harvest interpolation failures before the [E699] for the
            # same reason the CodegenSkip handler does: if the invariant
            # fires after some interp segments have already populated
            # `ctx._interp_inference_failures`, those would otherwise be
            # silently dropped.  Empirically invariants fire early
            # (before interp translation runs) so this is mostly
            # symmetry insurance — CodeRabbit nitpick on #658.
            self._harvest_interp_inference_failures(ctx)
            self._error(
                inv.node if inv.node is not None else decl,
                f"Internal compiler error while compiling "
                f"'{decl.name}': {inv.msg}",
                rationale="This is a codegen invariant violation — "
                "the type checker should have rejected the input "
                "before it reached this point.  Please file a bug "
                "report with the offending program.",
                error_code="E699",
            )
            return None

        if body_instrs is None:
            # #630 Tier 2 — surface a specific [E615] for each
            # interpolation segment whose Vera type couldn't be
            # inferred (see `_translate_interpolated_string` in
            # `vera/wasm/operators.py`), then fall through to the
            # generic [E602] function-skip.  Pre-#630 those segments
            # silently fell through to `to_string(...)` which reads
            # i64; an i32_pair value (String/Array) then tripped
            # `expected i64, found i32` at WASM validation, decoupled
            # from any source location.  Post-#630 the failure is
            # loud, source-located, and points at the specific
            # `\(...)` segment whose inference returned None.
            self._harvest_interp_inference_failures(ctx)
            self._warning(
                decl,
                f"Function '{decl.name}' body contains unsupported "
                f"expressions — skipped.",
                rationale="The WASM backend does not yet support all "
                "Vera expression types. This function will not appear "
                "in the compiled output.",
                error_code="E602",
            )
            return None

        # NOTE: resource / host-import flags accumulated on ``ctx`` are
        # propagated to the module ``self`` *after* ``_compile_postconditions``
        # below — not here — so a builtin or allocation used only inside an
        # ``ensures(...)`` predicate (lowered after this point) still gets its
        # import / memory declaration.  See the propagation block after the
        # postcondition compile (#808 / #823).

        # #758/#983: an @Int body narrowing into a @Nat return is guarded PER
        # NARROWING LEAF during body translation, never by a wrap of the whole
        # body, so a non-narrowing recursive tail call (`drain`) has nothing
        # after it and keeps its `return_call`.

        # Coerce body result if return type is i32 but body produces i64
        # (e.g. IntLit in a Byte-returning function)
        if ret_wt == "i32":
            body_result_type = ctx._expr_width(decl.body)
            if body_result_type == "i64":
                body_instrs.append("i32.wrap_i64")

        # Collect closures created during body compilation and lift them.
        # #1245: this is the FIRST of two lift passes — the second runs
        # after `_compile_postconditions` below, which is where a closure
        # written in a refined RETURN's predicate, a tuple return's
        # component guards, or an `ensures(...)` clause is registered.
        if self._lift_closures_or_drop(ctx, decl):
            return None

        # Compile postcondition checks (wrap around body result).
        # #912: a composite `==` on a genuinely non-Eq-derivable operand
        # (a `Tuple`, or an ADT with an `Array`/`Map` field) in an `ensures`
        # clause raises `AdtEqNotDerivableError` from the structural-Eq dispatch,
        # exactly as the body path does — but `_compile_postconditions` runs
        # OUTSIDE the body/closure try blocks above, so the exception escaped
        # uncaught (a Python traceback on a `check`-green program).  Catch it
        # here with the SAME clean E613 the body (line 407) and closure (line
        # 504) paths emit, dropping the function.  The *provable* free-type-var
        # shape (`@Box<T>.result == @Box<T>.0`) never reaches here — it is routed
        # to the scalar lowering by `_is_lost_type_arg_clone` before dispatch —
        # so this backstop only fires on operands the checker's own Eq gate
        # would reject (it does not yet gate contract position; a distinct gap).
        # #922: the catch also covers `CodegenSkip` — an unsupported `hash`/`show`
        # on a composite (e.g. `ensures(hash(recursiveADT) == 0)`) raises
        # `CodegenSkip`, not `AdtEqNotDerivableError`, and the pre-#922 narrow
        # catch let it escape uncaught.  It now degrades to a clean E602 via the
        # shared contract-predicate dispatcher.
        try:
            post_instrs = self._compile_postconditions(ctx, decl, env, ret_wt)
        except (AdtEqNotDerivableError, CodegenSkip) as exc:
            self._emit_contract_predicate_degradation(ctx, exc, decl)
            return None
        except CodegenInvariantError as inv:  # #939: complete the net here too.
            # The last of the four contract-lowering paths to gain the
            # `CodegenInvariantError` net (body / closure had it pre-#939; the
            # precondition path gained it in #939's first commit).  A `@T.n`
            # read in an `ensures(...)` clause of a generic instantiated at a
            # zero-size type (`Unit`, `Future<Unit>`) dangles in
            # `_translate_slot_ref`; without this catch it escaped `_compile_fn`
            # as a raw traceback on a `check`-green program (the #939-review
            # crash).  E206's `erases_to_unit` broadening now rejects that at
            # check, so this is the defensive backstop — but it MUST exist for
            # symmetry, exactly as the body/closure/precondition catches do.
            # MUST follow the `(AdtEqNotDerivableError, CodegenSkip)` catch
            # above (subclass).  Covered by tests/test_codegen_invariant_e699.py.
            self._harvest_interp_inference_failures(ctx)
            self._error(
                inv.node if inv.node is not None else decl,
                f"Internal compiler error while compiling '{decl.name}': "
                f"{inv.msg}",
                rationale="This is a codegen invariant violation — the type "
                "checker should have rejected the input before it reached this "
                "point.  Please file a bug report with the offending program.",
                error_code="E699",
            )
            return None

        # #1245: the SECOND lift pass.  `_compile_postconditions` lowers the
        # refined-RETURN guard, a tuple return's per-component guards, and
        # every `ensures(...)` predicate — all of which may construct a
        # closure, which registers on `ctx` only now.  With one pass, that
        # closure was created and never lifted: the module's function table
        # stayed empty, the `call_indirect` its construction emits was
        # orphaned, and the #1185 propagation dropped the function and every
        # caller — a check-green, verify-clean program compiling to ZERO
        # exports.  `_lift_pending_closures` consumes the pending list and
        # re-syncs the id counter, so this pass sees exactly the closures the
        # postcondition phase added.
        #
        # The two passes are deliberately NOT one transaction (PR #1250
        # review).  When this one reports a failed lift the function is
        # dropped while the FIRST pass's lifted closures stay committed, so
        # the module carries them as dead code.  Measured on a stubbed
        # second-pass failure: `$anon_0`/`$anon_1` and their `elem` entries
        # remain, contiguous and still aligned with their `closure_id`s, the
        # parent and its callers drop with the usual [E602]/[E620] chain, and
        # the module VALIDATES — so the cost is output size in a path no
        # check-green program reaches (every catch in
        # `_lift_closures_or_drop` is defensive; a closure-body failure is
        # caught inside `_compile_lifted_closure`), not a correctness one.
        # Deferring pass 1's commit would mean holding its four output
        # buffers uncommitted across the whole postcondition phase to buy
        # that back.
        if self._lift_closures_or_drop(ctx, decl):
            return None

        # Propagate resource / host-import flags from ``ctx`` to the module
        # ``self`` that ``_assemble_module`` reads.  This runs HERE — after the
        # precondition (`_compile_preconditions`), body (`translate_block`),
        # lifted-closure, AND postcondition (`_compile_postconditions`) lowering
        # — because ``ctx`` accumulates these flags across every one of those
        # phases.  Propagating earlier (the historical position, before
        # postconditions) dropped any flag a builtin or allocation set while
        # lowering an ``ensures(...)`` predicate, so the import / memory / GC
        # declaration was omitted and the orphaned `call`/`global.get` failed
        # WAT compilation (#808 for the overflow signal; #823 for the other
        # host-import families and `$alloc`/`$gc_sp`).  Nothing between the old
        # position and here reads these flags — they are consumed only at module
        # assembly — so the move is purely additive in correctness.
        if ctx.needs_alloc:
            self._needs_alloc = True
        self._host_imports_used.update(ctx._host_imports_used)
        # #1744: and the State cells and Exn tags its code uses, so a
        # function dropped before this line declares none.
        self._declare_used(ctx)
        # #1479: the trap signal and the contract channel, merged HERE —
        # after the precondition, body, lifted-closure and postcondition
        # phases — because a check lowered in any of them raises its flag on
        # this context, and one merged earlier would leave a postcondition's
        # `call $vera.trap` pointing at an undeclared import.
        self._needs_trap = self._needs_trap or ctx._needs_trap
        self._needs_contract_fail = (
            self._needs_contract_fail or ctx._needs_contract_fail
        )
        # #773: structural-Eq helper functions generated while lowering this
        # body (deduped by name across the whole module at assembly).
        self._adt_eq_helpers.update(ctx._adt_eq_helpers)
        # #1542: composite-coercion walk helpers generated in this body.
        self._coercion_helpers.update(ctx._coercion_helpers)
        # #924: recursive show/hash helper functions generated while lowering
        # this body (deduped by name across the whole module at assembly).
        self._show_hash_helpers.update(ctx._show_hash_helpers)
        # #1676: the Map and Set functions this body calls, and the ones a
        # host calls, which the module exports.
        self._collection_helpers.update(ctx._collection_helpers)
        self._collection_exports |= ctx._collection_exports

        # #517: the work a surviving `return_call` must not skip.  No check
        # follows one (the table's rule chose the tail calls, and the
        # tripwire below, `dead_check_tail_call`, refuses a check found
        # after one), so what is left is the function's own bookkeeping:
        #
        # - the GC epilogue (restore ``$gc_sp``, push the result) runs only
        #   for an allocating function; ``return_call`` would leak this
        #   frame's shadow-stack slots once per iteration, so (#549) every
        #   ``return_call`` site restores ``$gc_sp`` to its entry value
        #   immediately before the jump, and the callee's prologue saves a
        #   clean baseline;
        # - the decreases guard's chain state (#1172), restored or carried
        #   per site below.
        #
        # ``gc_sp_save`` is pre-allocated so the per-site restore and the
        # function's GC prologue/epilogue share the same local index.
        gc_sp_save: int | None = (
            ctx.alloc_local("i32") if ctx.needs_alloc else None
        )

        if dec_restore_instrs:
            # #1172: the decreases guard's tail-call discipline — TCO is
            # PRESERVED for the dominant self-recursive case, which #517
            # exists for (`decreases` is mandatory on pure recursion, so
            # demoting guarded functions would have un-fixed the
            # documented iteration idiom's 1M-depth property).  Per
            # surviving ``return_call`` in this guarded function:
            #   - self-recursive: prepend the site check + state restore
            #     built by `_dec_self_tail_prefix` (capture args, verify
            #     the hop decreases against the live chain globals, close
            #     out this activation's state, re-push) and keep the
            #     ``return_call`` — the chain rides the site checks;
            #   - a DIFFERENT guarded target: demote to a plain ``call``
            #     (the mutual-tail corner: with the frame elided, no
            #     restore placement both preserves the chain and unwinds
            #     it; the entry check then covers every hop, at
            #     native-stack depth);
            #   - an unguarded target: prepend the restores only (this
            #     activation ends here; the callee never touches this
            #     function's chain state).
            # An untranslatable self-tail prefix demotes that site the
            # same way — the check is never partially emitted.  The GC
            # prepend below composes: it touches only ``$gc_sp``.
            patched_dec: list[str] = []
            # #1695: the prefix's checks are re-keyed at each splice to the
            # rows of that call's re-evaluation, in the body's order.
            self_tail_calls = ctx._self_tail_calls(decl)
            spliced = 0
            for instr in body_instrs:
                stripped = instr.lstrip()
                if not stripped.startswith("return_call "):
                    patched_dec.append(instr)
                    continue
                # A declaration's symbol is `$:` + its link name; a generated
                # function's is neither this one nor a guarded one.
                wasm_target = stripped.split()[1].lstrip("$")
                target = (source_name(wasm_target)
                          if wasm_target.startswith(SYMBOL_PREFIX) else None)
                ws = instr[: len(instr) - len(stripped)]
                if target == decl.name:
                    if dec_self_tail is not None:
                        try:
                            if spliced >= len(self_tail_calls):
                                raise CodegenInvariantError(
                                    "a self-recursive return_call with no "
                                    "tail call of the body to re-key its "
                                    "measure checks to (#1695)", decl)
                            copy = ctx._rekey_checks(
                                dec_self_tail,
                                ("measure_call",
                                 self_tail_calls[spliced].node_id))
                        except CodegenInvariantError as inv:
                            # One loud [E699] for the function, as every
                            # earlier phase of `_compile_fn` reports one.
                            self._harvest_interp_inference_failures(ctx)
                            self._error(
                                inv.node if inv.node is not None else decl,
                                "Internal compiler error while compiling "
                                f"'{decl.name}': {inv.msg}",
                                rationale="This is a codegen invariant "
                                "violation — the type checker should have "
                                "rejected the input before it reached this "
                                "point.  Please file a bug report with the "
                                "offending program.",
                                error_code="E699",
                            )
                            return None
                        spliced += 1
                        patched_dec.extend(ws + part for part in copy)
                        patched_dec.append(instr)
                    else:
                        patched_dec.append(
                            instr.replace("return_call ", "call ", 1))
                elif target in self._dec_guarded_names:
                    patched_dec.append(
                        instr.replace("return_call ", "call ", 1))
                else:
                    # PR #1179 review F2: an UNGUARDED tail target can
                    # trampoline straight back into this function; the
                    # old prepend-restores-then-transfer sequence zeroed
                    # the chain first, so every re-entry re-baselined
                    # and a constant measure looped forever.  Demote
                    # like the mutual-tail case: plain-call semantics
                    # keep the chain live across the callee, and the
                    # single exit's restores run when the value returns.
                    patched_dec.append(
                        instr.replace("return_call ", "call ", 1))
            body_instrs = patched_dec

        if ctx.needs_alloc:
            # #549: GC-aware TCO.  Prepend a ``$gc_sp`` restore
            # immediately before each ``return_call`` so the
            # callee's prologue saves a clean baseline rather than
            # inheriting the leaked shadow-stack slots from this
            # frame's arg-evaluation leg.  Args are already on the
            # WASM operand stack at the return_call site; the
            # restore touches only the ``$gc_sp`` global, not the
            # operand stack, so args transfer atomically to the
            # callee, and an allocating tail-recursive function
            # iterates indefinitely without unbounded shadow-stack
            # growth.
            assert gc_sp_save is not None  # noqa: S101 - narrows int | None for mypy
            patched: list[str] = []
            for instr in body_instrs:
                if instr.lstrip().startswith("return_call "):
                    # Preserve the return_call line's leading
                    # whitespace so the inserted restore visually
                    # nests at the same depth.  Without this, an
                    # `if/else`-nested ``return_call`` (which carries
                    # an inline 2-space indent from
                    # ``vera/wasm/operators.py``'s if/else emission)
                    # ends up with `local.get N` / `global.set $gc_sp`
                    # lines rendered 2 spaces shallower in the WAT.
                    # Functionally inert (WAT is whitespace-
                    # insensitive) but visually misleading.  Tracked
                    # for principled fixup in #672.
                    prefix = instr[: len(instr) - len(instr.lstrip())]
                    patched.append(f"{prefix}local.get {gc_sp_save}")
                    patched.append(f"{prefix}global.set $gc_sp")
                patched.append(instr)
            body_instrs = patched

        # Build GC prologue/epilogue (only when function allocates)
        gc_prologue: list[str] = []
        gc_epilogue: list[str] = []
        if ctx.needs_alloc:
            assert gc_sp_save is not None  # noqa: S101 - narrows int | None for mypy
            gc_prologue.append("global.get $gc_sp")
            gc_prologue.append(f"local.set {gc_sp_save}")
            for pidx in gc_pointer_params:
                gc_prologue.extend(gc_shadow_push(pidx))

            # Determine if return type is a heap pointer (#1255: from the
            # REPRESENTATION base, the closure return's twin).
            ret_is_pointer = False
            if ret_wt == "i32":
                ret_is_pointer = is_gc_pointer_base(
                    self._family_base_te(decl.return_type),
                )
            elif ret_wt == "i32_pair":
                ret_is_pointer = True

            if ret_wt == "i32_pair":
                gc_ret_ptr = ctx.alloc_local("i32")
                gc_ret_len = ctx.alloc_local("i32")
                gc_epilogue.append(f"local.set {gc_ret_len}")
                gc_epilogue.append(f"local.set {gc_ret_ptr}")
                gc_epilogue.append(f"local.get {gc_sp_save}")
                gc_epilogue.append("global.set $gc_sp")
                if ret_is_pointer:
                    gc_epilogue.extend(gc_shadow_push(gc_ret_ptr))
                gc_epilogue.append(f"local.get {gc_ret_ptr}")
                gc_epilogue.append(f"local.get {gc_ret_len}")
            elif ret_wt is not None:
                gc_ret = ctx.alloc_local(ret_wt)
                gc_epilogue.append(f"local.set {gc_ret}")
                gc_epilogue.append(f"local.get {gc_sp_save}")
                gc_epilogue.append("global.set $gc_sp")
                if ret_is_pointer:
                    gc_epilogue.extend(gc_shadow_push(gc_ret))
                gc_epilogue.append(f"local.get {gc_ret}")
            else:
                # Void/Unit — no return value to save
                gc_epilogue.append(f"local.get {gc_sp_save}")
                gc_epilogue.append("global.set $gc_sp")

        # Assemble function WAT.  #1479: an entry point declaring `Exn<T>`
        # is exported through the boundary that names an escaping exception.
        boundary = (self._exn_boundary(decl, param_parts, result_part)
                    if export else None)
        export_part = (f' (export "{decl.name}")'
                       if export and boundary is None else "")
        signature = (" " + " ".join(param_parts)) if param_parts else ""
        signature += result_part
        # #1694: a declaration's symbol is `$:` + its link name, which no
        # function code generation generates for itself can spell.
        header = f"  (func ${symbol(decl.name)}{export_part}{signature}"
        # Extra locals (from let bindings + contract temps + GC saves)
        local_lines = [f"    {d}" for d in ctx.extra_locals_wat()]

        # #1851: a split function's entry, under the declaration's symbol
        # and export.  It roots its pointer parameters (the check reads
        # them after the body returns, when the body's frame no longer
        # holds them), takes the `old()` snapshot, calls the body once
        # with the arguments its caller passed, and runs the check after
        # the body on what the body returns: the check every caller's value
        # passes.  It holds no `return_call`.  The body below is the
        # function as any function without that check compiles.
        entry_lines: list[str] = []
        if split:
            entry_lines = [header, *local_lines]
            entry_lines.extend(f"    {i}" for i in gc_prologue)
            entry_lines.extend(f"    {i}" for i in snapshot_instrs)
            entry_lines.extend(
                f"    local.get {i}" for i in range(len(param_parts)))
            entry_lines.append(f"    call ${body_symbol(decl.name)}")
            entry_lines.extend(f"    {i}" for i in post_instrs)
            entry_lines.extend(f"    {i}" for i in gc_epilogue)
            entry_lines.append("  )")
            header = f"  (func ${body_symbol(decl.name)}{signature}"
            snapshot_instrs, post_instrs = [], []

        lines = [header, *local_lines]

        # GC prologue: save gc_sp, push pointer params
        for instr in gc_prologue:
            lines.append(f"    {instr}")

        # Precondition checks (at function entry)
        for instr in pre_instrs:
            lines.append(f"    {instr}")

        # Old state snapshots (for postcondition old() references)
        for instr in snapshot_instrs:
            lines.append(f"    {instr}")

        # Body instructions
        for instr in body_instrs:
            lines.append(f"    {instr}")

        # Postcondition checks (after body, wraps result)
        for instr in post_instrs:
            lines.append(f"    {instr}")

        # #1172: decreases-guard restores — every non-trap exit puts the
        # function's chain state back to what this activation saved, so a
        # finished call leaves no residue that would spuriously trap a
        # sibling call.  Trap paths need no restore (the instance dies).
        # A `return_call` CAN survive in a guarded function — the
        # self-recursive and unguarded-target tail sites keep TCO — but
        # those sites carry their restores inline (the `dec_self_tail`
        # prefix / `dec_restore_instrs` prepend), so together with this
        # single fall-through exit every live return is covered.  An
        # unwinding `throw` covers nothing, which is why an
        # Exn-declaring function gets no guard at all (see
        # `_compile_decreases_entry`).
        for instr in dec_restore_instrs:
            lines.append(f"    {instr}")

        # GC epilogue: save result, restore gc_sp, push result, return
        for instr in gc_epilogue:
            lines.append(f"    {instr}")

        lines.append("  )")
        # #1849: the tripwire behind `ObligationTable.tail_calls`.  No
        # recorded check may stand after a `return_call` on the path its
        # value leaves by (`checks_after`), where it would never run: a
        # guard kind the rule does not see is refused with one [E699]
        # naming the function, rather than compiled dead.
        dead = dead_check_tail_call(lines)
        if dead is not None:
            self._harvest_interp_inference_failures(ctx)
            self._error(
                decl,
                f"Internal compiler error while compiling '{decl.name}': a "
                f"runtime check follows the tail call '{dead}', so it would "
                "never run (#1849)",
                rationale="This is a codegen invariant violation — the "
                "obligation table's tail-call rule let a call leave by "
                "return_call although a check of its result is emitted after "
                "it.",
                fix="No change to the program is the remedy: report it, "
                "with this diagnostic, at https://github.com/aallan/vera/issues",
                spec_ref='Chapter 0, Section 0.5.1 "Diagnostic Structure"',
                error_code="E699",
            )
            return None
        # #1851: and the entry transfers nowhere: its check runs after the
        # body returns, so a `return_call` there would skip it.
        transfer = next((ln.strip() for ln in entry_lines
                         if _word(ln).startswith("return_call")), None)
        if transfer is not None:
            self._harvest_interp_inference_failures(ctx)
            self._error(
                decl,
                f"Internal compiler error while compiling '{decl.name}': the "
                f"entry of a split function holds the tail call '{transfer}', "
                "which would skip the check after its body (#1851)",
                rationale="This is a codegen invariant violation — a split "
                "function's entry calls its body and runs the check once; "
                "only the body may leave by return_call.",
                fix="No change to the program is the remedy: report it, "
                "with this diagnostic, at https://github.com/aallan/vera/issues",
                spec_ref='Chapter 0, Section 0.5.1 "Diagnostic Structure"',
                error_code="E699",
            )
            return None
        lines = [*entry_lines, *lines]
        if boundary is not None:
            lines.append(boundary)
        return "\n".join(lines)
