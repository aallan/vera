// vera-runtime.mjs — Browser/Node.js runtime for compiled Vera WASM modules.
//
// Provides JavaScript implementations of every WASM host import that the
// Python/wasmtime reference runtime provides (vera/codegen/api.py).
// A single file, zero dependencies, works with ANY compiled Vera program.
//
// Usage (browser):
//   import init, { call, getStdout } from './vera-runtime.mjs';
//   await init('./module.wasm');
//   call('main');
//   console.log(getStdout());
//
// Usage (Node.js):
//   import { initFromBytes, call, getStdout } from './vera-runtime.mjs';
//   import { readFileSync } from 'fs';
//   await initFromBytes(readFileSync('./module.wasm'));
//   call('main');
//
// Architecture:
//   init() introspects the WASM module's imports via WebAssembly.Module.imports()
//   and dynamically builds the import object.  Only bindings for imports the
//   module actually declares are registered.  State<T> types are pattern-matched
//   from state_get_*/state_put_* import names.
//
// CRITICAL: Never cache TypedArray views across WASM calls — memory.buffer
// can detach on memory.grow.  Always re-read memory.buffer before each access.

// ---------------------------------------------------------------------------
// Module state (singleton)
// ---------------------------------------------------------------------------

let wasm = null;       // WebAssembly instance exports
// #1694: the module exports its runtime (memory, allocator, GC globals,
// wrapper registration) under names no Vera identifier can spell, so a
// program's public `alloc` is exported beside the allocator.  The prefix
// is `vera.runtime.RUNTIME_EXPORT_PREFIX`.
const RUNTIME_EXPORT_PREFIX = 'vera.';

/** The runtime's export *name* (`memory`, `alloc`, `gc_sp`, …). */
function rt(name) {
  return wasm[RUNTIME_EXPORT_PREFIX + name];
}
let stdoutBuf = '';    // Captured IO.print output
let stderrBuf = '';    // Captured IO.stderr output (#463)
let lastViolation = ''; // Last contract violation message
let lastTrap = null; // #1479: { code, message } a named check passed to vera.trap

// BEGIN GENERATED TRAP TABLE: vera/trap_registry.py browser_trap_table().
// tests/test_named_traps_1479.py requires this block to equal that function's
// output, so this runtime names every trap exactly as wasmtime and the WASI
// host do.  Regenerate it from there rather than editing it here.
const TRAP_TABLE = {
  "kinds": {
    "assertion_failed": {
      "code": 5,
      "description": "Assertion failed",
      "fix": "An `assert(...)` evaluated to false at run time: the property it states did not hold at that point, so either the property or the code reaching it is wrong \u2014 the message quotes the assertion.  When the property follows from the function's inputs, state it as a `requires(...)` so every caller must establish it and `vera verify` proves the assertion at compile time (Tier 1); `vera verify` also reports an assertion it can prove false as E507.",
      "siteMessage": true
    },
    "contract_violation": {
      "code": 0,
      "description": "Contract violation",
      "fix": "",
      "siteMessage": true
    },
    "divide_by_zero": {
      "code": 0,
      "description": "Integer division by zero",
      "fix": "Add a precondition `requires(divisor != 0)` on the function performing the division, or guard the division site with a non-zero check.  The Z3 verifier will then prove the division is safe at every call site at compile time.",
      "siteMessage": false
    },
    "float_conversion": {
      "code": 8,
      "description": "Float64 value outside the @Int range",
      "fix": "A `Float64` \u2192 `Int` conversion (`float_to_int`, `floor`, `ceil` or `round`) was given NaN, an infinity, or a value whose integer part lies outside `@Int`'s range `[-2^63, 2^63)`, none of which an `@Int` can hold.  Check the value first \u2014 `float_is_nan(x)`, `float_is_infinite(x)` and a range bound \u2014 in a `requires(...)` or an explicit branch; `vera verify` reports a constant argument it can prove out of the domain as E529.",
      "siteMessage": true
    },
    "heap_exhausted": {
      "code": 9,
      "description": "Heap exhausted",
      "fix": "The program ran out of heap memory.  The heap has a 2 GiB ceiling \u2014 one allocation, and all live data together, must stay below 2^31 bytes (`$alloc` in `vera/codegen/assembly.py`) \u2014 and the host may refuse to grow memory before that.  The collector has already reclaimed everything unreachable when this fires, so the live data itself is too large: build smaller values (a very long `string_repeat`, `array_range` or accumulated string is the usual cause), or process the input in pieces instead of holding it all at once.  Under `--target wasi-p2`, one host result (an argument list, a line of input) must also fit the adapter's 64 KiB arena.",
      "siteMessage": false
    },
    "host_error": {
      "code": 0,
      "description": "Host binding error",
      "fix": "",
      "siteMessage": true
    },
    "index_out_of_bounds": {
      "code": 6,
      "description": "Array index out of bounds",
      "fix": "An array index fell outside `[0, array_length(arr))`, so the read would have been outside the array.  Add a precondition naming the index and the array \u2014 `requires(i >= 0 && i < array_length(arr))` \u2014 or guard the access with an explicit branch, and `vera verify` proves the index in bounds at compile time (Tier 1); it reports an index it can prove out of bounds as E527.",
      "siteMessage": true
    },
    "nat_guard": {
      "code": 2,
      "description": "Negative value bound into a @Nat slot",
      "fix": "A negative `@Int` was bound into a `@Nat` slot \u2014 a `let @Nat = <@Int>`, a match or tuple-destructure binding, a constructor field, or a call / effect-operation argument whose formal is `@Nat`.  The verifier could not prove the value non-negative, so it left a runtime check here (Tier 3).  Add a `requires(... >= 0)` precondition, or narrow through an explicit branch (`if x >= 0 then { ... }`), so Z3 discharges it at compile time and the check becomes dead.",
      "siteMessage": false
    },
    "nat_underflow": {
      "code": 4,
      "description": "@Nat subtraction would be negative",
      "fix": "A `@Nat` subtraction's right operand was larger than its left, so the result would have been negative, which no `@Nat` can hold.  The verifier could not prove the operands ordered, so it left a runtime check here (Tier 3).  Add the `requires(lhs >= rhs)` the message names to the enclosing function, or branch on the comparison first (`if lhs >= rhs then { lhs - rhs } else { ... }`), or compute in `@Int` where a negative result means something; `vera verify` then discharges the `nat_sub` obligation at compile time.",
      "siteMessage": true
    },
    "out_of_bounds": {
      "code": 0,
      "description": "Out-of-bounds memory access",
      "fix": "A linear-memory load or store fell outside the module's memory.  Every array index and `string_char_code` index is bounds-checked before its access and reports `index_out_of_bounds` or `string_index_out_of_bounds` instead, and `string_slice` clamps its indices, so no check on a value your program computed reaches this kind: a runtime helper (`gc_collect`, `alloc`, a host binding) read or wrote outside memory, which is a bug in Vera rather than in the program \u2014 please file a minimal reproducer at https://github.com/aallan/vera/issues/new.",
      "siteMessage": false
    },
    "overflow": {
      "code": 1,
      "description": "Integer overflow",
      "fix": "Integer arithmetic produced a value outside the representable range \u2014 the signed i64 range `[-2^63, 2^63)`, which `@Nat` shares as its non-negative half `[0, 2^63)`; `abs(-2^63)` is `2^63`, past it too.  Add a `requires` precondition that constrains the operands so Z3 can prove the result is representable, or change the operation to a saturating / checked variant via a helper function.",
      "siteMessage": false
    },
    "stack_exhausted": {
      "code": 0,
      "description": "WASM call stack exhausted",
      "fix": "Vera compiles tail-position calls to WASM `return_call` (#517, shipped in v0.0.126; allocating tail calls covered by GC-aware TCO in #549, v0.0.154), so iteration-shaped recursion runs in constant stack space \u2014 if you're still hitting this trap the recursion isn't actually in tail position.  Restructure with an accumulator parameter so the recursive call is the LAST thing the function does (no work after it, no `let`-binding of its result, no enclosing arithmetic).  A postcondition or a refined return type does not cost a function its self tail calls: the check code generation compiles for it runs once, where the function returns to its caller (#1851).  What still compiles a call in tail position to plain `call`: a guard on the call's result where it becomes a type with a `Nat` component (an `@Option<Int>` returned as `@Option<Nat>`); a tail call between two functions that recurse through each other under `decreases` clauses (mutual recursion is bounded by the call stack); and a tail call of another function from a function with a postcondition that never calls itself in tail position.  Where the iteration walks a collection, use `array_fold` / `array_map`, which compile to WASM loops rather than recursion; otherwise write the loop as one function calling itself, or keep the recursion's depth inside the engine's call stack, a few tens of thousands of steps.",
      "siteMessage": false
    },
    "string_index_out_of_bounds": {
      "code": 7,
      "description": "String index out of bounds",
      "fix": "`string_char_code(s, i)` reads the byte at index `i`, so `i` must lie in `[0, string_length(s))`.  `string_length` counts the BYTES of the UTF-8 encoding, not characters, so a string holding non-ASCII text is longer than its character count.  Add `requires(i >= 0 && i < string_length(s))`, or guard the call with an explicit branch.",
      "siteMessage": true
    },
    "uncaught_exception": {
      "code": 10,
      "description": "Uncaught exception",
      "fix": "An `Exn<T>` was thrown and no `handle[Exn<T>]` caught it before the call returned to the host: the entry point declares `Exn<T>` in its effect row, which lets the exception leave it.  Catch it where the program starts \u2014 wrap the throwing call in `handle[Exn<T>] { throw(@T) -> ... } in { ... }` inside `main`, or inside the function `vera run --fn` or `vera test` called \u2014 or stop declaring `Exn<T>` on that function once nothing in it throws.",
      "siteMessage": true
    },
    "unknown": {
      "code": 0,
      "description": "Unclassified trap",
      "fix": "",
      "siteMessage": false
    },
    "unreachable": {
      "code": 0,
      "description": "Reached `unreachable` WASM instruction",
      "fix": "Three causes reach this trap, and none of them is a check on a value the program computed \u2014 every such check reports its own kind.  (1) GC shadow-stack overflow, which is what a DEEP RECURSION through a function holding heap references hits: every live frame roots its pointer parameters, its allocations, and the values it binds out of them, and the shadow stack holds 4 096 roots in total (16 KiB \u2014 `GC_STACK_SIZE` in `vera/codegen/assembly.py`).  A recursion that traps at a depth close to 4 096 divided by a small integer is this one: reduce the heap values live across the recursive call, or restructure so the call is in tail position (#549 GC-aware TCO restores `$gc_sp` at each hop, so the chain runs in constant shadow space).  (2) Under `--target wasi-p2`, a standard stream, file or HTTP body the host provides failed part-way through an operation \u2014 a write to a closed stdout, a read error on stdin \u2014 and the adapter stopped the program rather than lose data.  The host's I/O failed, not the program's logic: check what the program's input and output are connected to.  (3) An internal consistency check failed: a garbage-collector invariant (`VERA_GC_CHECK_MARKS`), a runtime tripwire, or code the compiler places where execution cannot arrive \u2014 after a call that never returns (`IO.exit`, a handler that always throws) or in a function it dropped.  A well-typed program cannot reach any of these, so reaching one is a bug in Vera: please file a minimal reproducer at https://github.com/aallan/vera/issues/new.",
      "siteMessage": false
    }
  },
  "native": [
    [
      "divide by zero",
      "divide_by_zero"
    ],
    [
      "remainder by zero",
      "divide_by_zero"
    ],
    [
      "divide result unrepresentable",
      "overflow"
    ],
    [
      "float unrepresentable in integer range",
      "float_conversion"
    ],
    [
      "memory access out of bounds",
      "out_of_bounds"
    ],
    [
      "unreachable",
      "unreachable"
    ]
  ]
};
// END GENERATED TRAP TABLE
const stateCells = {}; // State<T> stacks: { TypeName: [value, ...] } — top is [-1]
// #920: the WASM value type (`i32`/`i64`/`f64`) of each State<T> cell, keyed
// by the mangled type suffix — the SAME key as `stateCells`.  Populated from
// the module's own `state_*` import declarations in `buildImportObject`, this
// is the authoritative scalar-vs-pointer distinction the default cell value
// must respect (see `stateDefaultFor`).
const stateWasmTypes = {};
let stdinQueue = [];   // Pre-queued input lines for IO.read_line
let cliArgs = [];      // Command-line arguments for IO.args
let envVars = {};      // Environment variables for IO.get_env
let exitCode = null;   // Set by IO.exit

// ``ignoreBOM: true`` means "do not treat a leading U+FEFF specially",
// which is the opposite of what the name suggests and the only setting
// that reads a Vera string back unchanged (#1303 review).  The default
// (false) REMOVES a BOM at the start of the buffer, so every string
// whose first character was U+FEFF lost it crossing into the host:
// `IO.print` dropped it, `json_parse` silently accepted a
// BOM-prefixed document the reference host refuses, and
// `decimal_from_string` accepted a BOM-padded decimal.  These bytes are
// a string payload, not a document with an encoding signature — the
// reference host's ``safe_utf8_decode`` never strips one.
const decoder = new TextDecoder('utf-8', { ignoreBOM: true });
const encoder = new TextEncoder();

// ---------------------------------------------------------------------------
// Memory access helpers
// ---------------------------------------------------------------------------

/** The module's runtime export `name`, which the host needs: a module
 * without it is a `RuntimeInvariantError` (the Python host's
 * `vera.runtime.runtime_item`), never the `TypeError` of using `undefined`,
 * which a failure-valued import would return as its failure value (#1502). */
function rtRequired(name) {
  const item = wasm ? rt(name) : undefined;
  if (item === undefined) {
    throw new RuntimeInvariantError(
      `the module exports no ${RUNTIME_EXPORT_PREFIX}${name}, which the host reads; `
      + 'it was not built by this compiler for this runtime (a runtime defect: '
      + 'please report it)');
  }
  return item;
}

/** Get the WASM linear memory (never cache the buffer). */
function mem() {
  return rtRequired('memory');
}

/**
 * The buffer of linear memory, with `[offset, offset + n)` inside it: a
 * range outside it is a value the module handed over that the host cannot
 * read or write, the runtime's own defect, and it stops the program as the
 * native host's `out_of_bounds` (`heap._require_readable`), never as a
 * `RangeError` a failure-valued import would return as its failure value
 * (#1502).
 */
function memIn(offset, n, what) {
  const buffer = mem().buffer;
  if (!(offset >= 0 && n >= 0 && offset + n <= buffer.byteLength)) {
    throw new RuntimeInvariantError(
      `out of bounds memory access: host ${what} of ${n} byte(s) at offset `
      + `${offset} exceeds WASM memory size ${buffer.byteLength}`, 'out_of_bounds');
  }
  return buffer;
}

/** Read a UTF-8 string from WASM memory. */
function readString(ptr, len) {
  if (len === 0) return '';
  return decoder.decode(new Uint8Array(memIn(ptr, len, 'string read'), ptr, len));
}

/** Write raw bytes into WASM memory at the given offset. */
function writeBytes(offset, data) {
  new Uint8Array(memIn(offset, data.length, 'write'), offset, data.length).set(data);
}

/** Write a little-endian i32 into WASM memory. */
function writeI32(offset, value) {
  new DataView(memIn(offset, 4, 'i32 write')).setInt32(offset, value | 0, true);
}

/** Read a little-endian i32 from WASM memory. */
function readI32(offset) {
  return new DataView(memIn(offset, 4, 'i32 read')).getInt32(offset, true);
}

/** Write a little-endian i64 into WASM memory. */
function writeI64(offset, value) {
  new DataView(memIn(offset, 8, 'i64 write')).setBigInt64(offset, BigInt(value), true);
}

/** Read a little-endian i64 from WASM memory. */
function readI64(offset) {
  return new DataView(memIn(offset, 8, 'i64 read')).getBigInt64(offset, true);
}

/** Write a little-endian f64 into WASM memory. */
function writeF64(offset, value) {
  new DataView(memIn(offset, 8, 'f64 write')).setFloat64(offset, value, true);
}

/** Read a little-endian f64 from WASM memory. */
function readF64(offset) {
  return new DataView(memIn(offset, 8, 'f64 read')).getFloat64(offset, true);
}

/** Call the exported $alloc to allocate WASM heap memory. */
function alloc(size) {
  return rtRequired('alloc')(size);
}

/** Allocate a UTF-8 string in WASM memory; returns [ptr, len]. */
function allocString(str) {
  const encoded = encoder.encode(str);
  if (encoded.length === 0) return [0, 0];
  const ptr = alloc(encoded.length);
  writeBytes(ptr, encoded);
  return [ptr, encoded.length];
}

// ---------------------------------------------------------------------------
// ADT allocation helpers (mirror api.py _alloc_result_*, _alloc_option_*)
// ---------------------------------------------------------------------------

/**
 * Root a freshly-allocated WASM heap pointer on the GC shadow stack
 * across fn(), then pop it.  No-op when the module has no GC
 * infrastructure (then $alloc never collects, so nothing can sweep ptr)
 * or when ptr is 0 (the GC's "not a heap object" sentinel).  Mirrors the
 * CLI _ShadowGuard discipline for host-side ADT builders; folded into
 * #706 to close a pre-existing rooting gap in these helpers.
 */
function gcRooted(ptr, fn) {
  if (ptr === 0 || !wasm || !rt('gc_sp') || !rt('gc_stack_limit')) {
    return fn();
  }
  const sp = rt('gc_sp').value;
  // #860, following #791: slot-complete bound.  The write below is FOUR
  // bytes at [sp..sp+3], so an sp with 1-3 bytes of headroom passed
  // `sp >= limit` and then spilled past the window.  Unreachable while
  // generated code advances $gc_sp in 4-byte steps from a 4-aligned base
  // — defence in depth, matching the CLI `_ShadowGuard.push` predicate.
  if (sp < 0) throw negativeShadowSp(sp);
  if (sp + 4 > rt('gc_stack_limit').value) {
    throw new ShadowStackOverflow('GC shadow stack overflow in browser runtime (gcRooted)');
  }
  writeI32(sp, ptr | 0);
  rt('gc_sp').value = sp + 4;
  try {
    return fn();
  } finally {
    rt('gc_sp').value = sp;
  }
}

// PR #707 review: JS-side shadow-stack push/pop using
// the exported ``$gc_sp`` / ``$gc_stack_limit`` mutable globals
// (added in v0.0.158 / #692 for host-side rooting).  Needed
// because the JS multi-alloc patterns (``allocMapOf``, the
// markdown tree builders, and any future caller) have the same
// root-discipline problem as the CLI ``_ShadowGuard``: a
// freshly-allocated wrapper held only in a JS local is invisible
// to the conservative GC scan, so a sub-alloc that fires
// ``$gc_collect`` can reclaim it.  The wrap-table region (below
// ``gc_heap_start``) is NOT walked by the mark phase, so
// ``register_wrapper`` alone isn't enough — explicit shadow-stack
// rooting is required.
//
// #744: hoisted from the ``buildImportObject`` closure to module
// scope so the top-level markdown builders (``writeMdInline`` /
// ``writeMdBlock`` and their array helpers) can use the same
// primitives as ``writeJson`` / ``writeHtml``.  They only touch
// the module-level ``wasm`` binding, so behavior is unchanged for
// the closure-scoped callers.
//
// ``gcShadowPush`` reads $gc_sp, writes the value, advances $gc_sp.
// ``gcShadowPop`` decrements $gc_sp.  Stack-discipline must be
// strict — callers MUST pair push with pop on every exit path
// (try/finally), or run under ``gcGuard`` which restores $gc_sp
// wholesale on exit.
// PR #707 review (silent-failure-hunter C1): symmetric with the
// CLI-side ``_ShadowGuard`` discipline — raise rather than silently
// degrade.  A caller reaching this point (allocMapOf, the
// markdown builders, et al.) requires the value to be rooted across
// an allocation window; if ``$gc_sp`` / ``$gc_stack_limit`` are
// missing the module was compiled without GC support but is still
// trying to build multi-alloc values — that's a build-config bug
// and should surface immediately, not as a downstream UAF.
function gcShadowPush(value) {
  if (!wasm || !rt('gc_sp') || !rt('gc_stack_limit')) {
    throw new RuntimeInvariantError(
      '#707 browser runtime: $gc_sp / $gc_stack_limit not exported; ' +
      'module was built without GC support — multi-alloc host builders ' +
      '(JSON / HTML / markdown) cannot root intermediates.  Recompile ' +
      'with GC enabled (a module that allocates, or declares a JSON, ' +
      'HTML, Decimal or Markdown import, has it).'
    );
  }
  const sp = rt('gc_sp').value;
  // #860, following #791: slot-complete bound — see `gcRooted` above.
  if (sp < 0) throw negativeShadowSp(sp);
  if (sp + 4 > rt('gc_stack_limit').value) {
    throw new ShadowStackOverflow('GC shadow stack overflow in browser runtime');
  }
  writeI32(sp, value | 0);
  rt('gc_sp').value = sp + 4;
}
function gcShadowPop() {
  // Symmetric guard with gcShadowPush — see comment above.  Both
  // checked against the same export-pair invariant (gc_sp and
  // gc_stack_limit travel together) so the pop won't underflow if
  // a future module ever exports one but not the other.
  if (!wasm || !rt('gc_sp') || !rt('gc_stack_limit')) {
    throw new RuntimeInvariantError(
      '#707 browser runtime: gcShadowPop called without $gc_sp / ' +
      '$gc_stack_limit exports — push/pop must be balanced under ' +
      'the same export-pair invariant'
    );
  }
  rt('gc_sp').value -= 4;
}

// #708 (PR #707): JS-side parallel of the CLI
// ``_ShadowGuard`` context manager added in v0.0.158 for #692.
// ``writeJson`` / ``writeHtml`` / ``writeMdBlock`` (#744) are
// multi-alloc walkers — they build a tree of heap blocks via
// repeated ``alloc()`` and JS-local pointer holding.  Without
// explicit shadow-stack rooting, intermediates (e.g. JArray's
// ``arrPtr`` between its allocation and the writes into it) are
// reclaimed by EAGER_GC and the resulting tree has dangling
// pointers — observed empirically as ``json_array_length``
// returning 0 instead of the JArray length.
//
// ``gcGuard`` saves ``$gc_sp`` at entry and restores it on exit
// (success OR exception), atomically popping every push made
// within the callback.  Equivalent to ``_ShadowGuard.__enter__/
// __exit__``.  Caller pushes intermediates via ``gcShadowPush``;
// the guard pops them all at the end without per-push bookkeeping.
function gcGuard(fn) {
  if (!wasm || !rt('gc_sp')) {
    // Module without GC infrastructure — just call.  This is fine
    // because such modules can't fire $gc_collect either.
    return fn();
  }
  const savedSp = rt('gc_sp').value;
  try {
    return fn();
  } finally {
    rt('gc_sp').value = savedSp;
  }
}

// #1502: the roots of one host walk over a tree, held in a heap block —
// the twin of the Python host's ``_HostRoots`` (``vera/runtime/heap.py``).
// A walk building or reading a JSON, HTML or Markdown tree holds the
// intermediates of every node on the path to the node it is at: for a
// deep tree, more than the shadow stack's 4,096 slots.  They are held in a
// block on the module's own heap instead, rooted by ONE shadow-stack slot,
// so the collector marks them through the block and their number is
// bounded by the heap.  A full block is replaced by one twice its size,
// allocated while the old one (and the root being pushed) is still
// rooted.  A walk takes ``mark()`` before a node and ``release(mark)``
// after it, so its roots are those of the path; released words are zeroed.
const HOST_ROOTS_INITIAL_CAPACITY = 64;
class HostRoots {
  constructor() {
    this.slot = rt('gc_sp').value;
    gcShadowPush(0);
    this.block = 0;
    this.capacity = 0;
    this.count = 0;
  }
  push(ptr) {
    if (this.count === this.capacity) this.grow(ptr);
    writeI32(this.block + 4 * this.count, ptr);
    this.count += 1;
    return ptr;
  }
  mark() {
    return this.count;
  }
  release(mark) {
    if (this.count > mark) {
      const start = this.block + 4 * mark;
      const n = 4 * (this.count - mark);
      new Uint8Array(memIn(start, n, 'write'), start, n).fill(0);
      this.count = mark;
    }
  }
  grow(ptr) {
    const capacity = Math.max(HOST_ROOTS_INITIAL_CAPACITY, 2 * this.capacity);
    const block = gcGuard(() => {
      gcShadowPush(ptr);
      return alloc(4 * capacity);
    });
    const bytes = new Uint8Array(memIn(block, 4 * capacity, 'write'));
    if (this.count > 0) {
      memIn(this.block, 4 * this.count, 'read');
      bytes.copyWithin(block, this.block, this.block + 4 * this.count);
    }
    bytes.fill(0, block + 4 * this.count, block + 4 * capacity);
    writeI32(this.slot, block);
    this.block = block;
    this.capacity = capacity;
  }
}

/** Run ``fn(roots)`` with a fresh ``HostRoots``, its slot popped on the way
 *  out, on success and on a throw. */
function withHostRoots(fn) {
  const savedSp = rt('gc_sp').value;
  try {
    return fn(new HostRoots());
  } finally {
    rt('gc_sp').value = savedSp;
  }
}

/**
 * Run a walk written as generators (#1502): ``start`` and every generator
 * its requests make through ``step(request)`` run on an explicit stack,
 * not the JS call stack, so no depth of tree ends the walk.  A node's
 * generator yields a request for each node it holds and is sent back that
 * node's result; ``yield*`` is used only for a node's own array helpers,
 * never across nodes.
 */
function driveWalk(start, step) {
  const stack = [start];
  let sent;
  for (;;) {
    const next = stack[stack.length - 1].next(sent);
    if (next.done) {
      stack.pop();
      if (stack.length === 0) return next.value;
      sent = next.value;
      continue;
    }
    stack.push(step(next.value));
    sent = undefined;
  }
}

/** Allocate Result.Ok(String) → heap pointer. Tag=0, str at +4/+8. */
function allocResultOkString(str) {
  const [strPtr, strLen] = allocString(str);
  // GC-rooting (folded into #706): strPtr lives only in this JS local
  // across the struct alloc; root it so a GC there can't sweep it.
  return gcRooted(strPtr, () => {
    const ptr = alloc(12);
    writeI32(ptr, 0);            // tag = Ok
    writeI32(ptr + 4, strPtr);
    writeI32(ptr + 8, strLen);
    return ptr;
  });
}

/** Allocate Result.Err(String) → heap pointer. Tag=1, str at +4/+8. */
function allocResultErrString(str) {
  const [strPtr, strLen] = allocString(str);
  // GC-rooting (folded into #706): see allocResultOkString.
  return gcRooted(strPtr, () => {
    const ptr = alloc(12);
    writeI32(ptr, 1);            // tag = Err
    writeI32(ptr + 4, strPtr);
    writeI32(ptr + 8, strLen);
    return ptr;
  });
}

/** Allocate Result.Ok(()) → heap pointer. Tag=0, no payload. */
function allocResultOkUnit() {
  const ptr = alloc(4);
  writeI32(ptr, 0);            // tag = Ok
  return ptr;
}

/** Allocate Result.Ok(i32) → heap pointer. Tag=0, value at +4. */
function allocResultOkI32(value) {
  // GC-rooting (#706): root the heap-pointer payload across the struct
  // alloc.  Harmless for the one Bool caller (0 no-ops, 1 is out of heap
  // range); redundant-safe for callers that already root (json/html parse).
  return gcRooted(value, () => {
    const ptr = alloc(8);
    writeI32(ptr, 0);            // tag = Ok
    writeI32(ptr + 4, value);
    return ptr;
  });
}

/** Allocate Option.Some(String) → heap pointer. Tag=1, str at +4/+8. */
function allocOptionSomeString(str) {
  const [strPtr, strLen] = allocString(str);
  // GC-rooting (#706): root strPtr across the option-struct alloc.
  return gcRooted(strPtr, () => {
    const ptr = alloc(12);
    writeI32(ptr, 1);            // tag = Some
    writeI32(ptr + 4, strPtr);
    writeI32(ptr + 8, strLen);
    return ptr;
  });
}

/** Allocate Option.None → heap pointer. Tag=0, no payload. */
function allocOptionNone() {
  const ptr = alloc(4);
  writeI32(ptr, 0);            // tag = None
  return ptr;
}

/** Allocate Option.Some(i32_value) on the WASM heap. */
function allocOptionSomeI32(val) {
  const ptr = alloc(8);
  writeI32(ptr, 1);              // tag = Some
  writeI32(ptr + 4, val);        // payload
  return ptr;
}

/** Allocate an Ordering value: 0=Less, 1=Equal, 2=Greater. */
function allocOrdering(tag) {
  const ptr = alloc(4);
  writeI32(ptr, tag);
  return ptr;
}

/** Allocate Array<String> → [backingPtr, count]. Each element is 8 bytes. */
function allocArrayOfStrings(strings) {
  const count = strings.length;
  if (count === 0) return [0, 0];
  const backingPtr = alloc(count * 8);
  // GC-rooting (#706): root the backing array across the per-element
  // string allocs.
  return gcRooted(backingPtr, () => {
    for (let i = 0; i < count; i++) {
      const [sPtr, sLen] = allocString(strings[i]);
      writeI32(backingPtr + i * 8, sPtr);
      writeI32(backingPtr + i * 8 + 4, sLen);
    }
    return [backingPtr, count];
  });
}

// ---------------------------------------------------------------------------
// IO host functions (mirror api.py lines 290-423)
// ---------------------------------------------------------------------------

/** vera.print(ptr, len) → capture to stdout buffer. */
function hostPrint(ptr, len) {
  stdoutBuf += readString(ptr, len);
}

/**
 * vera.read_char() → Result<String, String> heap ptr.  #618
 *
 * Browser stub returning Err — actual implementation requires JSPI
 * for the suspend/resume primitive (a keypress listener pushes
 * characters into a queue, then read_char suspends the WASM call
 * and resumes on the next keypress).  Same primitive #609 needs
 * for IO.sleep; until that lands, terminal-style real-time programs
 * compile cleanly for --target browser but error at runtime.
 */
function hostReadChar() {
  return allocResultErrString(
    'IO.read_char not yet supported in browser target ' +
    '(depends on JSPI suspend/resume; tracking: #603)',
  );
}

/** vera.read_line() → [ptr, len] string pair. */
function hostReadLine() {
  let line;
  if (stdinQueue.length > 0) {
    line = stdinQueue.shift();
  } else if (typeof globalThis.prompt === 'function') {
    line = globalThis.prompt('Input:') || '';
  } else {
    line = '';
  }
  return allocString(line);
}

/** vera.read_file(pathPtr, pathLen) → Result<String, String> heap ptr. */
function hostReadFile(_pathPtr, _pathLen) {
  return allocResultErrString('File I/O not available in browser');
}

/** vera.write_file(pPtr, pLen, dPtr, dLen) → Result<Unit, String> heap ptr. */
function hostWriteFile(_pPtr, _pLen, _dPtr, _dLen) {
  return allocResultErrString('File I/O not available in browser');
}

/** vera.read_bytes(pathPtr, pathLen) → Result<Array<Byte>, String> heap ptr. */
function hostReadBytes(_pathPtr, _pathLen) {
  return allocResultErrString('File I/O not available in browser');
}

/** vera.write_bytes(pPtr, pLen, dPtr, dLen) → Result<Unit, String> heap ptr. */
function hostWriteBytes(_pPtr, _pLen, _dPtr, _dLen) {
  return allocResultErrString('File I/O not available in browser');
}

/** vera.args() → [backingPtr, count] Array<String>. */
function hostArgs() {
  return allocArrayOfStrings(cliArgs);
}

/** Sentinel error for IO.exit — mirrors _VeraExit in api.py. */
class VeraExit extends Error {
  constructor(code) {
    super(`IO.exit(${code})`);
    this.name = 'VeraExit';
    this.code = Number(code);
  }
}

/** vera.exit(code) → throw VeraExit. */
function hostExit(code) {
  throw new VeraExit(code);
}

/** vera.get_env(namePtr, nameLen) → Option<String> heap ptr. */
function hostGetEnv(namePtr, nameLen) {
  const name = readString(namePtr, nameLen);
  const value = envVars[name];
  if (value !== undefined) {
    return allocOptionSomeString(value);
  }
  return allocOptionNone();
}

/** vera.sleep(ms) → busy-wait (browser has no synchronous sleep). #463
 *
 * Vera's IO effect is synchronous: `IO.sleep(ms)` must return after
 * roughly `ms` milliseconds without yielding the main thread.
 * Node/Python back it with `time.sleep`; in a browser we have
 * neither `Atomics.wait` on the main thread nor an async bridge
 * into the linear-memory ABI, so we busy-wait on `performance.now()`.
 * The trade is: accuracy within ~1ms, but blocks rendering for the
 * duration.  Programs with short sleeps (animation frames, rate-
 * limiting) work correctly; long sleeps should be avoided in the
 * browser runtime. */
function hostSleep(ms) {
  if (ms <= 0) return;
  const now = typeof performance !== 'undefined' && performance.now
    ? () => performance.now()
    : () => Date.now();
  const deadline = now() + Number(ms);
  while (now() < deadline) { /* busy-wait */ }
}

/** vera.time() → i64 Unix time in ms.  Uses Date.now(). */
function hostTime() {
  // BigInt conversion — WASM i64 is marshalled as BigInt in modern JS.
  return BigInt(Date.now());
}

/** vera.stderr(ptr, len) → capture to stderr buffer. */
function hostStderr(ptr, len) {
  stderrBuf += readString(ptr, len);
}

// ---------------------------------------------------------------------------
// Contract violation reporting (mirror api.py lines 425-450)
// ---------------------------------------------------------------------------

/** vera.contract_fail(ptr, len) → store message; WASM executes unreachable. */
function hostContractFail(ptr, len) {
  lastViolation = readString(ptr, len);
}

/**
 * vera.trap(code, ptr, len) → a named check failed; WASM executes unreachable.
 * #1479: the one signal every named check raises — the kind as a code in
 * TRAP_TABLE, and the check's own message (when it carries one) as an interned
 * (ptr, len) — so `call()` reports that kind, message and Fix paragraph instead
 * of V8's bare "unreachable" (mirrors `host_trap` in vera/codegen/api.py).
 */
function hostTrap(code, ptr, len) {
  lastTrap = { code, message: len ? readString(ptr, len) : '' };
}

/**
 * vera.hash_key() → one 64-bit word of the key a module's String hash draws,
 * from the platform's cryptographic random source (#1736).  The module calls
 * it twice, on its first String hash, and keeps the two words as the key of
 * this instantiation (mirrors `_bind_hash_key` in vera/codegen/api.py).
 */
function hostHashKey() {
  const word = new BigInt64Array(1);
  globalThis.crypto.getRandomValues(word);
  return word[0];
}

/** A runtime trap, named: `kind`, the message, and the kind's Fix paragraph. */
class VeraTrap extends Error {
  constructor(kind, message, fix) {
    super(message);
    this.name = 'VeraTrap';
    this.kind = kind;
    this.fix = fix;
  }
}

/**
 * A refusal the spec names for a host-backed built-in (`Decimal`'s range and
 * digits, spec §9.7.2): it stops the program as `host_error` with its message,
 * and a failure-valued import does not turn it into its failure value.  The
 * Python host's `vera.runtime.boundary.HostRefusal`.
 */
class HostRefusal extends Error {
  constructor(message) {
    super(message);
    this.name = 'HostRefusal';
  }
}

/**
 * The runtime's own state is not what it must be (a missing export, a host
 * handle its table does not hold, a range of memory the host cannot read, a
 * marshalling walk meeting a tag no constructor has): never about the input,
 * so a failure-valued import lets it through and the program stops, as
 * `host_error` with this message or as the trap `kind` it names
 * (`out_of_bounds`).  The Python host's `vera.runtime.RuntimeInvariantError`.
 */
class RuntimeInvariantError extends Error {
  constructor(message, kind = 'host_error') {
    super(message);
    this.name = 'RuntimeInvariantError';
    this.kind = kind;
  }
}

/** A negative shadow-stack pointer: the runtime's own state, not an
 * overflow of the window (the Python host's `_ShadowGuard.push`). */
function negativeShadowSp(sp) {
  return new RuntimeInvariantError(
    `#692: the host shadow-stack pointer is negative (sp=${sp}); a runtime `
    + 'defect, please report it');
}

/** The host-side shadow-stack window is full (#692): the Python host's
 * `vera.runtime.heap.ShadowStackOverflow`. */
class ShadowStackOverflow extends Error {
  constructor(message) {
    super(message);
    this.name = 'ShadowStackOverflow';
  }
}

function trapOfKind(kind, message) {
  const row = TRAP_TABLE.kinds[kind];
  return new VeraTrap(kind, message || row.description, row.fix);
}

/**
 * Name what escaped an export the way `execute()` does on the native host:
 * the contract channel first, then the kind `vera.trap` signalled, then V8's
 * own message for an instruction that trapped by itself.  An exception that
 * left an export no boundary catches is `uncaught_exception`; anything else
 * is a host binding's own refusal, `host_error` with the binding's message —
 * so every error leaving `call()` carries a kind (#1479).
 */
function classifyTrap(e) {
  if (e instanceof RangeError && /call stack/i.test(String(e.message))) {
    // V8 reports call-stack exhaustion, WASM frames included, as a
    // RangeError ("Maximum call stack size exceeded"); any other RangeError
    // is a host binding's own.
    return trapOfKind('stack_exhausted', '');
  }
  if (typeof WebAssembly.Exception === 'function'
      && e instanceof WebAssembly.Exception) {
    return trapOfKind('uncaught_exception', '');
  }
  if (e instanceof RuntimeInvariantError && e.kind !== 'host_error') {
    // A range the host could not read: the native host's `out_of_bounds`.
    return trapOfKind(e.kind, '');
  }
  if (!(e instanceof WebAssembly.RuntimeError)) {
    const message = e && typeof e === 'object'
      ? (e.message || e.name || String(e)) : String(e);
    return trapOfKind('host_error', message);
  }
  if (lastViolation) return trapOfKind('contract_violation', lastViolation);
  if (lastTrap) {
    for (const [name, row] of Object.entries(TRAP_TABLE.kinds)) {
      if (row.code && row.code === lastTrap.code) {
        return trapOfKind(name, lastTrap.message);
      }
    }
  }
  const msg = String(e.message).toLowerCase();
  for (const [needle, kind] of TRAP_TABLE.native) {
    if (msg.includes(needle)) return trapOfKind(kind, '');
  }
  return new VeraTrap('unknown', e.message, '');
}

// ---------------------------------------------------------------------------
// Markdown parser (§9.7.3 subset)
// ---------------------------------------------------------------------------
// JS port of vera/markdown.py — same two-pass strategy:
//   Block pass: headings, code blocks, block quotes, lists, tables, breaks
//   Inline pass: emphasis, strong, code spans, links, images

// -- AST node classes --

class MdText { constructor(text) { this.tag = 'MdText'; this.text = text; } }
class MdCode { constructor(text) { this.tag = 'MdCode'; this.text = text; } }
class MdEmph { constructor(children) { this.tag = 'MdEmph'; this.children = children; } }
class MdStrong { constructor(children) { this.tag = 'MdStrong'; this.children = children; } }
class MdLink { constructor(children, url) { this.tag = 'MdLink'; this.children = children; this.url = url; } }
class MdImage { constructor(alt, url) { this.tag = 'MdImage'; this.alt = alt; this.url = url; } }

class MdParagraph { constructor(children) { this.tag = 'MdParagraph'; this.children = children; } }
class MdHeading { constructor(level, children) { this.tag = 'MdHeading'; this.level = level; this.children = children; } }
class MdCodeBlock { constructor(lang, code) { this.tag = 'MdCodeBlock'; this.lang = lang; this.code = code; } }
class MdBlockQuote { constructor(children) { this.tag = 'MdBlockQuote'; this.children = children; } }
class MdList { constructor(ordered, items) { this.tag = 'MdList'; this.ordered = ordered; this.items = items; } }
class MdThematicBreak { constructor() { this.tag = 'MdThematicBreak'; } }
class MdTable { constructor(rows) { this.tag = 'MdTable'; this.rows = rows; } }
class MdDocument { constructor(children) { this.tag = 'MdDocument'; this.children = children; } }

// --- BEGIN GENERATED: §9.7.3 Markdown grammar ---
// Source of truth: vera/markdown_grammar.py.  Do not hand-edit — the
// #1301 gate in tests/test_browser.py asserts this block is byte-for-byte
// what the generator emits.  Regenerate with:
//   python -c "from vera.markdown_grammar import js_grammar_block as g; print(g())"

const MD_WS_CHARS = " \t\r\u000b\f";
const MD_WS = "[ \\t\\r\\x0b\\x0c]";
const MD_PATTERNS = {
  "atx_heading": "^(#{1,6})[ \\t\\r\\x0b\\x0c]+([^\\n]*?)(?:[ \\t\\r\\x0b\\x0c]+#+[ \\t\\r\\x0b\\x0c]*)?$",
  "fence_open": "^(`{3,}|~{3,})[ \\t\\r\\x0b\\x0c]*([^\\n]*?)$",
  "thematic_break": "^(?:---+|\\*\\*\\*+|___+)[ \\t\\r\\x0b\\x0c]*$",
  "blockquote_line": "^>[ \\t\\r\\x0b\\x0c]?([^\\n]*)",
  "unordered_item": "^[-*+][ \\t\\r\\x0b\\x0c]+([^\\n]*)",
  "ordered_item": "^([0-9]+)[.)][ \\t\\r\\x0b\\x0c]+([^\\n]*)",
  "table_row": "^\\|([^\\n]+)\\|?[ \\t\\r\\x0b\\x0c]*$",
  "table_sep": "^\\|[ \\t\\r\\x0b\\x0c:]*-[- \\t\\r\\x0b\\x0c:|]*\\|?[ \\t\\r\\x0b\\x0c]*$",
};
const MD_CONTINUATION_INDENT = {
  "unordered": 2,
  "ordered": 3,
};
const MD_RE = {};
for (const [key, pattern] of Object.entries(MD_PATTERNS)) {
  MD_RE[key] = new RegExp(pattern);
}
function mdFenceClose(fenceChar, fenceLen) {
  const escaped = fenceChar === '`' ? '\\`' : '~';
  return new RegExp('^' + escaped + '{' + fenceLen + ',}' + MD_WS + '*$');
}
// --- END GENERATED: §9.7.3 Markdown grammar ---

/**
 * `str.strip()` over the grammar's own whitespace class.
 *
 * NOT `String.prototype.trim`, which strips a different set from
 * Python's `str.strip` — Unicode space separators and U+FEFF on one
 * side, the C1-adjacent controls on the other.  Two hosts trimming
 * different characters is the same drift the shared patterns close, one
 * level down (#1301).
 */
function mdTrim(text) {
  let start = 0;
  let end = text.length;
  while (start < end && MD_WS_CHARS.includes(text[start])) start++;
  while (end > start && MD_WS_CHARS.includes(text[end - 1])) end--;
  return text.slice(start, end);
}

/** Is this line nothing but grammar whitespace? */
function mdIsBlank(line) {
  return mdTrim(line) === '';
}

// -- Inline parser --

/**
 * Parse inline content, mirroring `_parse_inlines` in vera/markdown.py
 * statement for statement (#1301).
 *
 * Two properties of that mirror are load-bearing and were both absent
 * before.  Plain text accumulates in ONE buffer that is flushed only
 * when a real node is emitted, so a paragraph's text runs are maximal —
 * the browser used to push one `MdText` per scan segment, which renders
 * to the same string and is a different ADT, and that alone was 82% of
 * the measured divergence.  And a delimiter run is scanned by its
 * LENGTH rather than two characters at a time, so `***both***` opens a
 * three-long run whose leftover delimiter is resolved after the strong
 * span closes, instead of being read as `**` plus a stray `*`.
 */
function parseInlines(text) {
  const result = [];
  let i = 0;
  let buf = '';  // accumulator for plain text

  function flushText() {
    if (buf) {
      result.push(new MdText(buf));
      buf = '';
    }
  }

  while (i < text.length) {
    const ch = text[i];

    // Inline code span: a run of N backticks closes on the next run of N.
    if (ch === '`') {
      const runStart = i;
      while (i < text.length && text[i] === '`') i++;
      const runLen = i - runStart;
      const closePat = '`'.repeat(runLen);
      const closeIdx = text.indexOf(closePat, i);
      if (closeIdx !== -1) {
        flushText();
        let codeContent = text.slice(i, closeIdx);
        // Strip one leading/trailing space if both present — the pad the
        // renderer adds so a span's own spaces survive.
        if (codeContent.length >= 2 && codeContent[0] === ' '
            && codeContent[codeContent.length - 1] === ' ') {
          codeContent = codeContent.slice(1, -1);
        }
        result.push(new MdCode(codeContent));
        i = closeIdx + runLen;
      } else {
        buf += closePat;
      }
      continue;
    }

    // Image: ![alt](src)
    if (ch === '!' && i + 1 < text.length && text[i + 1] === '[') {
      const closeBracket = findMatchingBracket(text, i + 1);
      if (closeBracket !== null && closeBracket + 1 < text.length
          && text[closeBracket + 1] === '(') {
        const closeParen = text.indexOf(')', closeBracket + 2);
        if (closeParen !== -1) {
          flushText();
          result.push(new MdImage(
            text.slice(i + 2, closeBracket),
            text.slice(closeBracket + 2, closeParen),
          ));
          i = closeParen + 1;
          continue;
        }
      }
      buf += ch;
      i++;
      continue;
    }

    // Link: [text](url).  The closing bracket is the MATCHING one, so a
    // nested `[b]` inside the label does not end it early.
    if (ch === '[') {
      const closeBracket = findMatchingBracket(text, i);
      if (closeBracket !== null && closeBracket + 1 < text.length
          && text[closeBracket + 1] === '(') {
        const closeParen = text.indexOf(')', closeBracket + 2);
        if (closeParen !== -1) {
          flushText();
          result.push(new MdLink(
            parseInlines(text.slice(i + 1, closeBracket)),
            text.slice(closeBracket + 2, closeParen),
          ));
          i = closeParen + 1;
          continue;
        }
      }
      buf += ch;
      i++;
      continue;
    }

    // Strong (**) or emphasis (*), by delimiter-run length.
    if (ch === '*' || ch === '_') {
      const delim = ch;
      const runStart = i;
      while (i < text.length && text[i] === delim) i++;
      let runLen = i - runStart;

      if (runLen >= 2) {
        // Try strong first.
        const closeIdx = text.indexOf(delim + delim, i);
        if (closeIdx !== -1) {
          flushText();
          result.push(new MdStrong(parseInlines(text.slice(i, closeIdx))));
          i = closeIdx + 2;
          // Handle remaining delimiters from the opening run.
          const remaining = runLen - 2;
          if (remaining > 0) {
            const closeSingle = text.indexOf(delim, i);
            if (remaining === 1 && closeSingle !== -1) {
              result.push(new MdEmph(parseInlines(text.slice(i, closeSingle))));
              i = closeSingle + 1;
            } else {
              buf += delim.repeat(remaining);
            }
          }
          continue;
        }
        // Fall through to try single emphasis.
        i = runStart + 1;
        runLen = 1;
      }

      if (runLen === 1) {
        const closeIdx = text.indexOf(delim, i);
        if (closeIdx !== -1) {
          flushText();
          result.push(new MdEmph(parseInlines(text.slice(i, closeIdx))));
          i = closeIdx + 1;
        } else {
          buf += delim;
        }
        continue;
      }
    }

    // Plain character
    buf += ch;
    i++;
  }

  flushText();
  return result;
}

/** Find the matching `]` for a `[` at `start`; null if there is none. */
function findMatchingBracket(text, start) {
  if (start >= text.length || text[start] !== '[') return null;
  let depth = 0;
  let i = start;
  while (i < text.length) {
    if (text[i] === '[') depth++;
    else if (text[i] === ']') {
      depth--;
      if (depth === 0) return i;
    }
    i++;
  }
  return null;
}

// -- Block parser --

/**
 * Does this line open a block-level construct?  The disjunction of the
 * six branch predicates in `parseBlocks`, and the SAME regexes those
 * branches use — mirroring `_is_block_start` in vera/markdown.py.
 *
 * That identity is what makes the paragraph fallback terminate.  The old
 * port hand-wrote a second, slightly different list here and a third
 * inside the paragraph loop, so a line could be excluded from the
 * paragraph while no branch claimed it: `md_parse("# heading\r")` — an
 * ordinary CRLF document — spun forever, because ECMAScript's `.` does
 * not match `\r` and the heading branch therefore declined a line the
 * paragraph loop still refused.
 */
function isBlockStart(line) {
  return MD_RE.atx_heading.test(line)
    || MD_RE.fence_open.test(line)
    || MD_RE.thematic_break.test(line)
    || MD_RE.blockquote_line.test(line)
    || MD_RE.unordered_item.test(line)
    || MD_RE.ordered_item.test(line);
}

/**
 * Parse `lines[start..end)` into blocks, mirroring `_parse_blocks` in
 * vera/markdown.py — including the ORDER the constructs are tried in,
 * which decides which branch claims a line two of them could open.
 */
function parseBlocks(lines, start, end) {
  const blocks = [];
  let i = start;

  while (i < end) {
    const line = lines[i];

    // Blank line — skip
    if (mdIsBlank(line)) {
      i++;
      continue;
    }

    // ATX heading
    const heading = MD_RE.atx_heading.exec(line);
    if (heading) {
      blocks.push(new MdHeading(
        heading[1].length, parseInlines(mdTrim(heading[2])),
      ));
      i++;
      continue;
    }

    // Fenced code block
    const fence = MD_RE.fence_open.exec(line);
    if (fence) {
      const closeRe = mdFenceClose(fence[1][0], fence[1].length);
      const lang = mdTrim(fence[2]);
      const codeLines = [];
      i++;
      while (i < end) {
        if (closeRe.test(lines[i])) {
          i++;
          break;
        }
        codeLines.push(lines[i]);
        i++;
      }
      blocks.push(new MdCodeBlock(lang, codeLines.join('\n')));
      continue;
    }

    // Thematic break
    if (MD_RE.thematic_break.test(line)) {
      blocks.push(new MdThematicBreak());
      i++;
      continue;
    }

    // Block quote
    if (MD_RE.blockquote_line.test(line)) {
      const bqLines = [];
      while (i < end) {
        const marked = MD_RE.blockquote_line.exec(lines[i]);
        if (marked) {
          bqLines.push(marked[1]);
        } else if (!mdIsBlank(lines[i]) && !isBlockStart(lines[i])) {
          // Lazy continuation
          bqLines.push(lines[i]);
        } else {
          break;
        }
        i++;
      }
      blocks.push(new MdBlockQuote(parseBlocks(bqLines, 0, bqLines.length)));
      continue;
    }

    // GFM table (must have header + separator row)
    if (MD_RE.table_row.test(line) && i + 1 < end
        && MD_RE.table_sep.test(lines[i + 1])) {
      const rows = [parseTableRow(line)];
      i += 2;  // skip separator
      while (i < end && MD_RE.table_row.test(lines[i])) {
        rows.push(parseTableRow(lines[i]));
        i++;
      }
      blocks.push(new MdTable(rows));
      continue;
    }

    // Unordered list
    if (MD_RE.unordered_item.test(line)) {
      const items = [];
      const width = MD_CONTINUATION_INDENT.unordered;
      const indent = ' '.repeat(width);
      while (i < end) {
        const item = MD_RE.unordered_item.exec(lines[i]);
        if (!item) break;
        const itemLines = [item[1]];
        i++;
        // Continuation lines lose a FIXED width — the marker plus its
        // space — not all their leading whitespace, which is what keeps
        // a third nesting level distinguishable from a second.
        while (i < end && lines[i].startsWith(indent) && !mdIsBlank(lines[i])) {
          itemLines.push(lines[i].slice(width));
          i++;
        }
        // Skip blank lines between items, but only while the list
        // continues — a loose list is ONE list, not two.
        while (i < end && mdIsBlank(lines[i])) {
          i++;
          if (i < end && !MD_RE.unordered_item.test(lines[i])) break;
        }
        items.push(parseBlocks(itemLines, 0, itemLines.length));
      }
      blocks.push(new MdList(false, items));
      continue;
    }

    // Ordered list
    if (MD_RE.ordered_item.test(line)) {
      const items = [];
      const width = MD_CONTINUATION_INDENT.ordered;
      const indent = ' '.repeat(width);
      while (i < end) {
        const item = MD_RE.ordered_item.exec(lines[i]);
        if (!item) break;
        const itemLines = [item[2]];
        i++;
        while (i < end && lines[i].startsWith(indent) && !mdIsBlank(lines[i])) {
          itemLines.push(lines[i].slice(width));
          i++;
        }
        while (i < end && mdIsBlank(lines[i])) {
          i++;
          if (i < end && !MD_RE.ordered_item.test(lines[i])) break;
        }
        items.push(parseBlocks(itemLines, 0, itemLines.length));
      }
      blocks.push(new MdList(true, items));
      continue;
    }

    // Paragraph (default fallback — collect until blank or block start).
    // Reached only when `isBlockStart(line)` is false, so it always
    // consumes at least this line: that is the termination argument.
    const paraLines = [];
    while (i < end && !mdIsBlank(lines[i]) && !isBlockStart(lines[i])) {
      paraLines.push(lines[i]);
      i++;
    }
    if (paraLines.length > 0) {
      // Joined with a space, not a newline.  Spec §9.7.3 excludes hard
      // and soft line breaks from the ADT — "collapsed into paragraph
      // text" — so a paragraph's internal breaks have to go somewhere at
      // parse time or they survive into MdText, where no renderer can
      // tell them from text the author wrote.
      blocks.push(new MdParagraph(parseInlines(paraLines.join(' '))));
    }
  }
  return blocks;
}

function parseTableRow(line) {
  // Strip leading/trailing pipes and split
  let content = mdTrim(line);
  if (content.startsWith('|')) content = content.slice(1);
  if (content.endsWith('|')) content = content.slice(0, -1);
  return content.split('|').map(cell => parseInlines(mdTrim(cell)));
}

function parseMarkdown(text) {
  const lines = text.split('\n');
  return new MdDocument(parseBlocks(lines, 0, lines.length));
}

// Exported for the cross-runtime `md_parse` parity gate (#1301), which
// compares THIS parser's ADT against the Python reference's directly.  A
// comparison routed through `md_render` cannot see how a paragraph's
// plain-text runs are grouped — the runs concatenate to the same string —
// and that class was 82% of the measured divergence.
export { parseMarkdown };

// -- Renderer --

function renderInlineLeaf(node) {
  switch (node.tag) {
    case 'MdText': return node.text;
    case 'MdCode': {
      // One backtick longer than the content's longest run, padded only
      // when the content starts or ends with one — mirrors
      // _render_code_span.  A fixed two-backtick fence terminates on
      // the content's own `` and loses the rest.
      let longest = 0;
      let run = 0;
      for (const ch of node.text) {
        run = ch === '`' ? run + 1 : 0;
        if (run > longest) longest = run;
      }
      const fence = '`'.repeat(longest + 1);
      // #1303 review: also pad when the content itself starts AND ends
      // with a space.  parseInlines strips one such pair whenever the
      // fenced text is two characters or longer, so without a pad the
      // strip eats the content's own spaces and `MdCode(' x ')` comes
      // back as `MdCode('x')` — and `MdCode(' `x` ')` rendered to the
      // same bytes as `MdCode('`x`')`.  Mirrors _render_code_span.
      const stripsOwnSpaces = node.text.length >= 2
        && node.text.startsWith(' ') && node.text.endsWith(' ');
      const pad = (node.text.startsWith('`') || node.text.endsWith('`')
        || stripsOwnSpaces) ? ' ' : '';
      return fence + pad + node.text + pad + fence;
    }
    case 'MdImage': return '![' + node.alt + '](' + node.url + ')';
    default: return '';
  }
}

// #1502: the renderer and the queries below walk a tree with a loop over
// an explicit stack, not a recursion, so no depth or width of tree ends
// them; each returns what the recursive walk it replaced returned, and
// mirrors its twin in vera/markdown.py.

/** Render a run of inlines (an inline's children, a paragraph's) to text. */
function renderInlines(inlines) {
  // An open run: the inline holding it (null for the run asked for), the
  // run, and its inlines' text so far.
  const frames = [{ owner: null, run: inlines, done: [] }];
  for (;;) {
    const top = frames[frames.length - 1];
    if (top.done.length < top.run.length) {
      const inline = top.run[top.done.length];
      if (inline.tag === 'MdEmph' || inline.tag === 'MdStrong' || inline.tag === 'MdLink') {
        frames.push({ owner: inline, run: inline.children, done: [] });
      } else {
        top.done.push(renderInlineLeaf(inline));
      }
      continue;
    }
    frames.pop();
    let text = top.done.join('');
    if (top.owner === null) return text;
    if (top.owner.tag === 'MdEmph') text = '*' + text + '*';
    else if (top.owner.tag === 'MdStrong') text = '**' + text + '**';
    else text = '[' + text + '](' + top.owner.url + ')';
    frames[frames.length - 1].done.push(text);
  }
}

/** The blocks a block holds, in order (a list's items one after another),
 *  or null for a block that holds none. */
function mdBlockChildren(node) {
  if (node.tag === 'MdDocument' || node.tag === 'MdBlockQuote') return node.children;
  if (node.tag === 'MdList') return node.items.flat();
  return null;
}

/**
 * Render a block to an array of LINES, mirroring `_render_block` in
 * vera/markdown.py.
 *
 * #1294: the previous version returned one string and threaded a prefix
 * down as an `indent` argument, which a container could only apply to
 * the *first* line of each child — a fenced block inside a blockquote
 * lost the `> ` on its body, and re-rendering that output moved the
 * body out of the quote.  Lines are the unit a container prefixes, so
 * they are the unit this returns: every caller re-applies its own
 * prefix to every line it receives, which is what makes the render a
 * fixed point.
 */
function renderBlockLines(node) {
  // An open container: the block, its children, and their lines so far.
  const frames = [];
  let current = node;
  for (;;) {
    const children = mdBlockChildren(current);
    let result = null;
    if (children === null) {
      result = renderLeafBlockLines(current);
    } else {
      frames.push({ block: current, children, done: [] });
    }
    for (;;) {
      if (result !== null) {
        if (frames.length === 0) return result;
        frames[frames.length - 1].done.push(result);
      }
      const top = frames[frames.length - 1];
      if (top.done.length < top.children.length) {
        current = top.children[top.done.length];
        break;
      }
      frames.pop();
      result = renderContainerLines(top.block, top.done);
    }
  }
}

/** The lines of a document, quote or list, given its children's lines. */
function renderContainerLines(node, childLines) {
  const out = [];
  if (node.tag === 'MdDocument') {
    for (const lines of childLines) {
      // #1303 review: a child that renders to NOTHING — an MdList
      // with no items, an MdTable with no rows — must not drag a
      // separator in with it, or the blank line survives as a stray
      // the next parse cannot attribute to anything and the render
      // stops being a fixed point.  Mirrors _render_container.
      if (lines.length === 0) continue;
      if (out.length > 0) out.push('');
      out.push(...lines);
    }
    return out;
  }
  if (node.tag === 'MdBlockQuote') {
    // An empty quote still occupies a line; rendering it as nothing
    // makes the block vanish on re-parse (mirrors _render_container).
    if (node.children.length === 0) return ['>'];
    childLines.forEach((lines, i) => {
      // A child that renders nothing must not leave a bare '>'
      // standing for it (#1303 review; mirrors _render_container).
      if (lines.length === 0) return;
      // A bare '>' between children, mirroring _render_container:
      // without it a quote holding two paragraphs re-parses as one.
      if (i > 0 && out.length > 0) out.push('>');
      for (const line of lines) {
        out.push(line ? '> ' + line : '>');
      }
    });
    return out;
  }
  // MdList
  let k = 0;
  node.items.forEach((item, idx) => {
    const marker = node.ordered ? `${idx + 1}.` : '-';
    const indent = ' '.repeat(marker.length + 1);
    const itemLines = [];
    for (let c = 0; c < item.length; c++) {
      for (const line of childLines[k]) itemLines.push(line);
      k += 1;
    }
    if (itemLines.length === 0) {
      // #1303 review: an item with no blocks is a value the PARSER
      // produces — '- ' reads back as one empty item — so dropping
      // it deleted the item and renumbered every ordered item after
      // it.  The marker plus its space is what reads back; a bare
      // '-' is a paragraph, since both item patterns require the
      // whitespace.  Mirrors _render_container.
      out.push(marker + ' ');
      return;
    }
    itemLines.forEach((line, j) => {
      out.push(j === 0 ? marker + ' ' + line : indent + line);
    });
  });
  return out;
}

function renderLeafBlockLines(node) {
  switch (node.tag) {
    case 'MdParagraph':
      return [renderInlines(node.children)];
    case 'MdHeading':
      return ['#'.repeat(node.level) + ' ' + renderInlines(node.children)];
    case 'MdCodeBlock':
      return ['```' + node.lang, ...node.code.split('\n'), '```'];
    case 'MdThematicBreak':
      return ['---'];
    case 'MdTable': {
      if (node.rows.length === 0) return [];
      const cell = cells => renderInlines(cells);
      const out = ['| ' + node.rows[0].map(cell).join(' | ') + ' |'];
      out.push('| ' + node.rows[0].map(() => '---').join(' | ') + ' |');
      for (const row of node.rows.slice(1)) {
        out.push('| ' + row.map(cell).join(' | ') + ' |');
      }
      return out;
    }
    default:
      return [];
  }
}

function renderMarkdown(doc) {
  // Match Python's "\n".join(lines) — no trailing newline.
  return renderBlockLines(doc).join('\n');
}

// -- Query helpers --

/** A block and every block it holds, in document order. */
function* mdBlocksInOrder(block) {
  const pending = [block];
  while (pending.length > 0) {
    const node = pending.pop();
    yield node;
    const children = mdBlockChildren(node);
    if (children) {
      for (let i = children.length - 1; i >= 0; i--) pending.push(children[i]);
    }
  }
}

function hasHeading(block, level) {
  for (const node of mdBlocksInOrder(block)) {
    if (node.tag === 'MdHeading' && node.level === level) return true;
  }
  return false;
}

function hasCodeBlock(block, lang) {
  for (const node of mdBlocksInOrder(block)) {
    if (node.tag === 'MdCodeBlock' && node.lang === lang) return true;
  }
  return false;
}

function extractCodeBlocks(block, lang) {
  const result = [];
  for (const node of mdBlocksInOrder(block)) {
    if (node.tag === 'MdCodeBlock' && node.lang === lang) result.push(node.code);
  }
  return result;
}

// ---------------------------------------------------------------------------
// Markdown WASM marshalling (mirror vera/wasm/markdown.py)
// ---------------------------------------------------------------------------
// ADT byte layouts must match vera/codegen/registration.py exactly.

// MdInline tags: 0=MdText, 1=MdCode, 2=MdEmph, 3=MdStrong, 4=MdLink, 5=MdImage
// MdBlock tags:  0=MdParagraph, 1=MdHeading, 2=MdCodeBlock, 3=MdBlockQuote,
//                4=MdList, 5=MdThematicBreak, 6=MdTable, 7=MdDocument

// #744 GC-rooting discipline (the #692 / #708 sibling that was
// missed): these builders are multi-alloc walkers, so every
// intermediate heap pointer held only in a JS local must be rooted
// (``roots.push``, a ``HostRoots``, #1502) before any subsequent
// ``alloc()`` that could fire ``$gc_collect``.  The convention mirrors
// the CLI ``vera/wasm/markdown.py`` exactly: **allocate fields first,
// root them, allocate the body last** — that way the body's own pointer
// is never held in a JS local across another alloc, so the body never
// needs rooting.  Array helpers root their backing buffer before
// requesting children; element pointers are stored into the (rooted)
// backing immediately, making them reachable via the conservative scan
// without a per-element root.  Each node releases its roots once its body
// is written.  The returned root pointer is NOT rooted — the caller roots
// it before its next alloc (see ``hostMdParse``).

function* writeInlineArray(roots, inlines) {
  const count = inlines.length;
  if (count === 0) return [0, 0];
  const backingPtr = alloc(count * 4);
  roots.push(backingPtr);
  for (let i = 0; i < count; i++) {
    const ptr = yield [MD_INLINE, inlines[i]];
    writeI32(backingPtr + i * 4, ptr);
  }
  return [backingPtr, count];
}

function* writeMdInlineSteps(roots, node) {
  const mark = roots.mark();
  switch (node.tag) {
    case 'MdText': {  // tag=0, String at +4/+8, total=16
      const [sPtr, sLen] = allocString(node.text);
      if (sPtr !== 0) roots.push(sPtr);
      const ptr = alloc(12);
      writeI32(ptr, 0);
      writeI32(ptr + 4, sPtr);
      writeI32(ptr + 8, sLen);
      roots.release(mark);
      return ptr;
    }
    case 'MdCode': {  // tag=1, String at +4/+8, total=16
      const [sPtr, sLen] = allocString(node.text);
      if (sPtr !== 0) roots.push(sPtr);
      const ptr = alloc(12);
      writeI32(ptr, 1);
      writeI32(ptr + 4, sPtr);
      writeI32(ptr + 8, sLen);
      roots.release(mark);
      return ptr;
    }
    case 'MdEmph': {  // tag=2, Array at +4/+8, total=16
      // ``writeInlineArray`` already roots its backing buffer.
      const [aPtr, aLen] = yield* writeInlineArray(roots, node.children);
      const ptr = alloc(12);
      writeI32(ptr, 2);
      writeI32(ptr + 4, aPtr);
      writeI32(ptr + 8, aLen);
      roots.release(mark);
      return ptr;
    }
    case 'MdStrong': {  // tag=3, Array at +4/+8, total=16
      const [aPtr, aLen] = yield* writeInlineArray(roots, node.children);
      const ptr = alloc(12);
      writeI32(ptr, 3);
      writeI32(ptr + 4, aPtr);
      writeI32(ptr + 8, aLen);
      roots.release(mark);
      return ptr;
    }
    case 'MdLink': {  // tag=4, Array at +4/+8, String at +12/+16, total=24
      const [aPtr, aLen] = yield* writeInlineArray(roots, node.children);
      const [sPtr, sLen] = allocString(node.url);
      if (sPtr !== 0) roots.push(sPtr);
      const ptr = alloc(20);
      writeI32(ptr, 4);
      writeI32(ptr + 4, aPtr);
      writeI32(ptr + 8, aLen);
      writeI32(ptr + 12, sPtr);
      writeI32(ptr + 16, sLen);
      roots.release(mark);
      return ptr;
    }
    case 'MdImage': {  // tag=5, String at +4/+8, String at +12/+16, total=24
      const [s1Ptr, s1Len] = allocString(node.alt);
      if (s1Ptr !== 0) roots.push(s1Ptr);
      const [s2Ptr, s2Len] = allocString(node.url);
      if (s2Ptr !== 0) roots.push(s2Ptr);
      const ptr = alloc(20);
      writeI32(ptr, 5);
      writeI32(ptr + 4, s1Ptr);
      writeI32(ptr + 8, s1Len);
      writeI32(ptr + 12, s2Ptr);
      writeI32(ptr + 16, s2Len);
      roots.release(mark);
      return ptr;
    }
    default:
      throw new RuntimeInvariantError(`Unknown MdInline tag: ${node.tag}`);
  }
}

function* writeBlockArray(roots, blocks) {
  const count = blocks.length;
  if (count === 0) return [0, 0];
  const backingPtr = alloc(count * 4);
  roots.push(backingPtr);
  for (let i = 0; i < count; i++) {
    const ptr = yield [MD_BLOCK, blocks[i]];
    writeI32(backingPtr + i * 4, ptr);
  }
  return [backingPtr, count];
}

function* writeMdBlockSteps(roots, node) {
  const mark = roots.mark();
  switch (node.tag) {
    case 'MdParagraph': {  // tag=0, Array<MdInline> at +4/+8, total=16
      // ``writeInlineArray`` already roots its backing buffer.
      const [aPtr, aLen] = yield* writeInlineArray(roots, node.children);
      const ptr = alloc(12);
      writeI32(ptr, 0);
      writeI32(ptr + 4, aPtr);
      writeI32(ptr + 8, aLen);
      roots.release(mark);
      return ptr;
    }
    case 'MdHeading': {  // tag=1, Nat(i64) at +8, Array at +16/+20, total=24
      const [aPtr, aLen] = yield* writeInlineArray(roots, node.children);
      const ptr = alloc(24);
      writeI32(ptr, 1);
      writeI64(ptr + 8, node.level);
      writeI32(ptr + 16, aPtr);
      writeI32(ptr + 20, aLen);
      roots.release(mark);
      return ptr;
    }
    case 'MdCodeBlock': {  // tag=2, String at +4/+8, String at +12/+16, total=24
      const [s1Ptr, s1Len] = allocString(node.lang);
      if (s1Ptr !== 0) roots.push(s1Ptr);
      const [s2Ptr, s2Len] = allocString(node.code);
      if (s2Ptr !== 0) roots.push(s2Ptr);
      const ptr = alloc(20);
      writeI32(ptr, 2);
      writeI32(ptr + 4, s1Ptr);
      writeI32(ptr + 8, s1Len);
      writeI32(ptr + 12, s2Ptr);
      writeI32(ptr + 16, s2Len);
      roots.release(mark);
      return ptr;
    }
    case 'MdBlockQuote': {  // tag=3, Array<MdBlock> at +4/+8, total=16
      // ``writeBlockArray`` already roots its backing buffer.
      const [aPtr, aLen] = yield* writeBlockArray(roots, node.children);
      const ptr = alloc(12);
      writeI32(ptr, 3);
      writeI32(ptr + 4, aPtr);
      writeI32(ptr + 8, aLen);
      roots.release(mark);
      return ptr;
    }
    case 'MdList': {  // tag=4, Bool(i32) at +4, Array<Array<MdBlock>> at +8/+12, total=16
      // Each item is Array<MdBlock> — we need Array<Array<MdBlock>>.
      // Root the outer backing before recursing; each inner array's
      // (ptr, len) pair is stored into the rooted backing immediately.
      const count = node.items.length;
      let backingPtr = 0;
      if (count > 0) {
        // Each element is an i32_pair (ptr, len) = 8 bytes
        backingPtr = alloc(count * 8);
        roots.push(backingPtr);
        for (let i = 0; i < count; i++) {
          const [itemPtr, itemLen] = yield* writeBlockArray(roots, node.items[i]);
          writeI32(backingPtr + i * 8, itemPtr);
          writeI32(backingPtr + i * 8 + 4, itemLen);
        }
      }
      const ptr = alloc(16);
      writeI32(ptr, 4);
      writeI32(ptr + 4, node.ordered ? 1 : 0);
      writeI32(ptr + 8, backingPtr);
      writeI32(ptr + 12, count);
      roots.release(mark);
      return ptr;
    }
    case 'MdThematicBreak': {  // tag=5, no fields, total=8
      const ptr = alloc(4);
      writeI32(ptr, 5);
      roots.release(mark);
      return ptr;
    }
    case 'MdTable': {  // tag=6, Array<Array<Array<MdInline>>> at +4/+8, total=16
      // rows: Array<Array<Array<MdInline>>> — root the outer backing
      // AND each row's cell backing so all three levels of nesting
      // stay reachable during the inline-array recursion.
      const rowCount = node.rows.length;
      let rowsPtr = 0;
      if (rowCount > 0) {
        // Each row is Array<Array<MdInline>> — i32_pair (ptr, len) = 8 bytes
        rowsPtr = alloc(rowCount * 8);
        roots.push(rowsPtr);
        for (let ri = 0; ri < rowCount; ri++) {
          const row = node.rows[ri];
          const cellCount = row.length;
          let cellsPtr = 0;
          if (cellCount > 0) {
            // Each cell is Array<MdInline> — i32_pair = 8 bytes
            cellsPtr = alloc(cellCount * 8);
            roots.push(cellsPtr);
            for (let ci = 0; ci < cellCount; ci++) {
              const [cPtr, cLen] = yield* writeInlineArray(roots, row[ci]);
              writeI32(cellsPtr + ci * 8, cPtr);
              writeI32(cellsPtr + ci * 8 + 4, cLen);
            }
          }
          writeI32(rowsPtr + ri * 8, cellsPtr);
          writeI32(rowsPtr + ri * 8 + 4, cellCount);
        }
      }
      const ptr = alloc(12);
      writeI32(ptr, 6);
      writeI32(ptr + 4, rowsPtr);
      writeI32(ptr + 8, rowCount);
      roots.release(mark);
      return ptr;
    }
    case 'MdDocument': {  // tag=7, Array<MdBlock> at +4/+8, total=16
      const [aPtr, aLen] = yield* writeBlockArray(roots, node.children);
      const ptr = alloc(12);
      writeI32(ptr, 7);
      writeI32(ptr + 4, aPtr);
      writeI32(ptr + 8, aLen);
      roots.release(mark);
      return ptr;
    }
    default:
      throw new RuntimeInvariantError(`Unknown MdBlock tag: ${node.tag}`);
  }
}

// -- Read MdBlock/MdInline from WASM memory --

function* readInlineArray(ptr, len) {
  const result = [];
  for (let i = 0; i < len; i++) {
    const nodePtr = readI32(ptr + i * 4);
    result.push(yield [MD_INLINE, nodePtr]);
  }
  return result;
}

function* readMdInlineSteps(ptr) {
  const tag = readI32(ptr);
  switch (tag) {
    case 0: return new MdText(readString(readI32(ptr + 4), readI32(ptr + 8)));
    case 1: return new MdCode(readString(readI32(ptr + 4), readI32(ptr + 8)));
    case 2: return new MdEmph(yield* readInlineArray(readI32(ptr + 4), readI32(ptr + 8)));
    case 3: return new MdStrong(yield* readInlineArray(readI32(ptr + 4), readI32(ptr + 8)));
    case 4: return new MdLink(
      yield* readInlineArray(readI32(ptr + 4), readI32(ptr + 8)),
      readString(readI32(ptr + 12), readI32(ptr + 16))
    );
    case 5: return new MdImage(
      readString(readI32(ptr + 4), readI32(ptr + 8)),
      readString(readI32(ptr + 12), readI32(ptr + 16))
    );
    default: throw new RuntimeInvariantError(`Unknown MdInline tag: ${tag}`);
  }
}

function* readBlockArray(ptr, len) {
  const result = [];
  for (let i = 0; i < len; i++) {
    const nodePtr = readI32(ptr + i * 4);
    result.push(yield [MD_BLOCK, nodePtr]);
  }
  return result;
}

function* readMdBlockSteps(ptr) {
  const tag = readI32(ptr);
  switch (tag) {
    case 0: return new MdParagraph(yield* readInlineArray(readI32(ptr + 4), readI32(ptr + 8)));
    case 1: return new MdHeading(
      Number(readI64(ptr + 8)),
      yield* readInlineArray(readI32(ptr + 16), readI32(ptr + 20))
    );
    case 2: return new MdCodeBlock(
      readString(readI32(ptr + 4), readI32(ptr + 8)),
      readString(readI32(ptr + 12), readI32(ptr + 16))
    );
    case 3: return new MdBlockQuote(yield* readBlockArray(readI32(ptr + 4), readI32(ptr + 8)));
    case 4: {
      const ordered = readI32(ptr + 4) !== 0;
      const arrPtr = readI32(ptr + 8);
      const arrLen = readI32(ptr + 12);
      const items = [];
      for (let i = 0; i < arrLen; i++) {
        const itemPtr = readI32(arrPtr + i * 8);
        const itemLen = readI32(arrPtr + i * 8 + 4);
        items.push(yield* readBlockArray(itemPtr, itemLen));
      }
      return new MdList(ordered, items);
    }
    case 5: return new MdThematicBreak();
    case 6: {
      const rowsPtr = readI32(ptr + 4);
      const rowCount = readI32(ptr + 8);
      const rows = [];
      for (let ri = 0; ri < rowCount; ri++) {
        const cellsPtr = readI32(rowsPtr + ri * 8);
        const cellCount = readI32(rowsPtr + ri * 8 + 4);
        const row = [];
        for (let ci = 0; ci < cellCount; ci++) {
          const inlPtr = readI32(cellsPtr + ci * 8);
          const inlLen = readI32(cellsPtr + ci * 8 + 4);
          row.push(yield* readInlineArray(inlPtr, inlLen));
        }
        rows.push(row);
      }
      return new MdTable(rows);
    }
    case 7: return new MdDocument(yield* readBlockArray(readI32(ptr + 4), readI32(ptr + 8)));
    default: throw new RuntimeInvariantError(`Unknown MdBlock tag: ${tag}`);
  }
}

// #1502: the writers and readers above are generators run by
// ``driveWalk``, not recursions, so no depth of tree ends them: a node's
// generator yields ``[MD_INLINE, node]`` or ``[MD_BLOCK, node]`` for each
// node it holds and is sent back that node's pointer (write) or value
// (read).  Each node releases its own roots once its body is written, so
// the roots held are those of the path to the node being written.
const MD_INLINE = 0;
const MD_BLOCK = 1;

function writeMdBlock(roots, node) {
  const step = ([kind, n]) => (kind === MD_INLINE
    ? writeMdInlineSteps(roots, n) : writeMdBlockSteps(roots, n));
  return driveWalk(writeMdBlockSteps(roots, node), step);
}

function readMdBlock(ptr) {
  const step = ([kind, p]) => (kind === MD_INLINE ? readMdInlineSteps(p) : readMdBlockSteps(p));
  return driveWalk(readMdBlockSteps(ptr), step);
}

// -- Markdown host bindings --

/** vera.md_parse(ptr, len) → Result<MdBlock, String> heap ptr. */
function hostMdParse(ptr, len) {
  const text = readString(ptr, len);
  // The §9.7.3 parser reads every text: nothing it throws is a parse error
  // with a message of its own.  Whatever it throws (call-stack exhaustion on
  // deep nesting most of all) reaches the failure-value boundary
  // (`failureValued`, #1502), whose message is the runtime's own; a
  // `RuntimeInvariantError` from the builders below passes it, and stops
  // the program (the Python host's `host_md_parse`).
  const doc = parseMarkdown(text);
  // #744: same gcGuard discipline as the json_parse / html_parse
  // bindings — the whole tree walk runs under one guard (every
  // ``gcShadowPush`` made by the builders is popped wholesale on
  // exit), and the returned root is pushed before
  // ``allocResultOkI32``'s alloc can fire GC.
  return withHostRoots((roots) => {
    const blockPtr = writeMdBlock(roots, doc);
    roots.push(blockPtr);
    return allocResultOkI32(blockPtr);
  });
}

/** vera.md_render(blockPtr) → [ptr, len] string pair. */
function hostMdRender(blockPtr) {
  const block = readMdBlock(blockPtr);
  const text = renderMarkdown(block);
  return allocString(text);
}

/** vera.md_has_heading(blockPtr, level) → i32 bool. */
function hostMdHasHeading(blockPtr, level) {
  const block = readMdBlock(blockPtr);
  return hasHeading(block, Number(level)) ? 1 : 0;
}

/** vera.md_has_code_block(blockPtr, langPtr, langLen) → i32 bool. */
function hostMdHasCodeBlock(blockPtr, langPtr, langLen) {
  const block = readMdBlock(blockPtr);
  const lang = readString(langPtr, langLen);
  return hasCodeBlock(block, lang) ? 1 : 0;
}

/** vera.md_extract_code_blocks(blockPtr, langPtr, langLen) → [ptr, count]. */
function hostMdExtractCodeBlocks(blockPtr, langPtr, langLen) {
  const block = readMdBlock(blockPtr);
  const lang = readString(langPtr, langLen);
  const codes = extractCodeBlocks(block, lang);
  return allocArrayOfStrings(codes);
}

// ---------------------------------------------------------------------------
// Regex host functions (mirror api.py host_regex_* — §9.6.15)
// ---------------------------------------------------------------------------

/** vera.regex_match(inPtr, inLen, patPtr, patLen) → Result<Bool, String>. */
function hostRegexMatch(inPtr, inLen, patPtr, patLen) {
  const input = readString(inPtr, inLen);
  const pattern = readString(patPtr, patLen);
  try {
    const re = new RegExp(pattern);
    const matched = re.test(input);
    return allocResultOkI32(matched ? 1 : 0);
  } catch (e) {
    return allocResultErrString(regexRefusal(e));
  }
}

/**
 * The `Err` message for a pattern the engine will not take: `RegExp`'s own
 * `SyntaxError` text, as it was (spec §9.6.20).  Anything else a regex
 * binding throws is not a statement about the pattern: it is rethrown to
 * the failure-value boundary (`failureValued`, #1502), which gives the
 * runtime's own message, or lets a runtime invariant stop the program.
 */
function regexRefusal(e) {
  if (!(e instanceof SyntaxError)) throw e;
  return `invalid regex: ${e.message}`;
}

/** vera.regex_find(inPtr, inLen, patPtr, patLen) → Result<Option<String>, String>. */
function hostRegexFind(inPtr, inLen, patPtr, patLen) {
  const input = readString(inPtr, inLen);
  const pattern = readString(patPtr, patLen);
  try {
    const re = new RegExp(pattern);
    const m = input.match(re);
    let optionPtr;
    if (m) {
      optionPtr = allocOptionSomeString(m[0]);
    } else {
      optionPtr = allocOptionNone();
    }
    return allocResultOkI32(optionPtr);
  } catch (e) {
    return allocResultErrString(regexRefusal(e));
  }
}

/** vera.regex_find_all(inPtr, inLen, patPtr, patLen) → Result<Array<String>, String>. */
function hostRegexFindAll(inPtr, inLen, patPtr, patLen) {
  const input = readString(inPtr, inLen);
  const pattern = readString(patPtr, patLen);
  try {
    const re = new RegExp(pattern, 'g');
    const matches = [];
    let m;
    while ((m = re.exec(input)) !== null) {
      matches.push(m[0]);
      // Prevent infinite loop on zero-length matches
      if (m[0].length === 0) re.lastIndex++;
    }
    const [backingPtr, count] = allocArrayOfStrings(matches);
    // GC-rooting (#706): root backingPtr across the Result.Ok alloc.
    return gcRooted(backingPtr, () => {
      // Wrap in Result.Ok — layout: tag=0, backing_ptr, count (12 bytes)
      const ptr = alloc(12);
      writeI32(ptr, 0);              // tag = Ok
      writeI32(ptr + 4, backingPtr);
      writeI32(ptr + 8, count);
      return ptr;
    });
  } catch (e) {
    return allocResultErrString(regexRefusal(e));
  }
}

/** vera.regex_replace(inPtr, inLen, patPtr, patLen, repPtr, repLen) → Result<String, String>. */
function hostRegexReplace(inPtr, inLen, patPtr, patLen, repPtr, repLen) {
  const input = readString(inPtr, inLen);
  const pattern = readString(patPtr, patLen);
  const replacement = readString(repPtr, repLen);
  try {
    const re = new RegExp(pattern);  // no 'g' flag — first match only
    const result = input.replace(re, replacement);
    return allocResultOkString(result);
  } catch (e) {
    return allocResultErrString(regexRefusal(e));
  }
}

// ---------------------------------------------------------------------------
// Import object builder (dynamic introspection)
// ---------------------------------------------------------------------------

const IO_BINDINGS = {
  print: hostPrint,
  read_line: hostReadLine,
  read_char: hostReadChar,
  read_file: hostReadFile,
  write_file: hostWriteFile,
  read_bytes: hostReadBytes,
  write_bytes: hostWriteBytes,
  args: hostArgs,
  exit: hostExit,
  get_env: hostGetEnv,
  sleep: hostSleep,
  time: hostTime,
  stderr: hostStderr,
};

const MD_BINDINGS = {
  md_parse: hostMdParse,
  md_render: hostMdRender,
  md_has_heading: hostMdHasHeading,
  md_has_code_block: hostMdHasCodeBlock,
  md_extract_code_blocks: hostMdExtractCodeBlocks,
};

const REGEX_BINDINGS = {
  regex_match: hostRegexMatch,
  regex_find: hostRegexFind,
  regex_find_all: hostRegexFindAll,
  regex_replace: hostRegexReplace,
};

// #920: WASM value types, as encoded in the type section.
const _WASM_I32 = 0x7f;
const _WASM_I64 = 0x7e;
const _WASM_F64 = 0x7c;

/**
 * The correct initial value for a fresh State<T> cell, keyed on the WASM value
 * type of the cell's `state_*` host imports (#920).
 *
 * Node/browser WASM boundary coercion is strict and type-specific: an `i64`
 * result MUST be a JS BigInt (a plain number throws), while `i32`/`f64` results
 * MUST be plain numbers (a BigInt throws).  So the default is NOT "float vs
 * everything else" — it is exactly what `vera/runtime/state.py`'s
 * `_DEFAULT_STATE[wasm_t]` picks natively:
 *   - f64  → 0.0   (bare `State<Float64>`)
 *   - i64  → 0n    (bare `State<Int>` / `State<Nat>`)
 *   - i32  → 0     (heap pointers: every composite/ADT `State<T>`, and
 *                   `State<Bool>` / `State<Byte>`) — a NULL pointer, as number.
 * The pre-#920 `key.includes('Float')` heuristic mis-seeded composite pointer
 * cells whose mangled suffix lacked `Float` (e.g. `State<Option<Int>>`) with a
 * BigInt, which threw on the `i32` import the moment the default was read.
 *
 * @param {string} key Mangled type suffix (the `stateCells` / `stateWasmTypes`
 *   key), e.g. `Int`, `Tuple_LFloat64_CInt_R`.
 * @returns {number|bigint}
 */
function stateDefaultFor(key) {
  const wt = stateWasmTypes[key];
  if (wt === _WASM_F64) return 0.0;
  if (wt === _WASM_I64) return BigInt(0);
  // i32 (heap pointer / Bool / Byte) — and the defensive fallback for a key
  // whose type was never recorded — take the plain-number null/zero default.
  return 0;
}

/**
 * Record the WASM value type of every `state_*` host import into
 * `stateWasmTypes`, keyed by mangled type suffix (#920).
 *
 * The compiled `WebAssembly.Module` does not expose function signatures via
 * `WebAssembly.Module.imports()` (only `{module, name, kind}`), so this reads
 * the type + import sections of the raw module bytes directly.  Each
 * `state_get_<suffix>` import is `() -> wt` and `state_put_<suffix>` is
 * `(wt) -> ()`; both carry the same `wt`, which is the authoritative
 * scalar-vs-pointer type the cell default must match.
 *
 * A parse failure (truncated / unexpected bytes) leaves `stateWasmTypes`
 * as-is; unrecorded keys then fall back to the `i32`/number default in
 * `stateDefaultFor`, which is correct for every pointer-typed composite.
 *
 * @param {Uint8Array} bytes Raw WASM module bytes.
 */
function recordStateWasmTypes(bytes) {
  try {
    let off = 8; // skip 4-byte magic + 4-byte version

    const readU32 = () => {
      let result = 0, shift = 0, byte;
      do {
        byte = bytes[off++];
        result |= (byte & 0x7f) << shift;
        shift += 7;
      } while (byte & 0x80);
      return result >>> 0;
    };

    // funcTypes[i] = the sole result/param value type of type i, or null if it
    // is not a single-value 0->1 / 1->0 signature (state imports only use those).
    const funcTypes = [];
    const readValType = () => bytes[off++]; // single-byte numeric value type

    while (off < bytes.byteLength) {
      const sectionId = bytes[off++];
      const sectionLen = readU32();
      const sectionEnd = off + sectionLen;
      if (sectionId === 1) {
        // Type section
        const count = readU32();
        for (let i = 0; i < count; i++) {
          const form = bytes[off++]; // 0x60 = func
          if (form !== 0x60) { off = sectionEnd; break; }
          const nParams = readU32();
          const params = [];
          for (let p = 0; p < nParams; p++) params.push(readValType());
          const nResults = readU32();
          const results = [];
          for (let r = 0; r < nResults; r++) results.push(readValType());
          // state_get: 0 params, 1 result; state_put: 1 param, 0 results.
          if (nParams === 0 && nResults === 1) funcTypes.push(results[0]);
          else if (nParams === 1 && nResults === 0) funcTypes.push(params[0]);
          else funcTypes.push(null);
        }
      } else if (sectionId === 2) {
        // Import section
        const count = readU32();
        for (let i = 0; i < count; i++) {
          const modLen = readU32();
          const modName = decoder.decode(bytes.subarray(off, off + modLen));
          off += modLen;
          const nmLen = readU32();
          const name = decoder.decode(bytes.subarray(off, off + nmLen));
          off += nmLen;
          const kind = bytes[off++];
          if (kind === 0x00) {
            // function import: typeidx follows
            const typeIdx = readU32();
            if (modName === 'vera') {
              const m = name.match(/^state_(?:get|put)_(.+)$/);
              if (m && funcTypes[typeIdx] != null) {
                stateWasmTypes[m[1]] = funcTypes[typeIdx];
              }
            }
          } else if (kind === 0x01) {
            // table: reftype + limits
            off++; // reftype
            const flags = bytes[off++];
            readU32(); // min
            if (flags & 0x01) readU32(); // max
          } else if (kind === 0x02) {
            // memory: limits
            const flags = bytes[off++];
            readU32(); // min
            if (flags & 0x01) readU32(); // max
          } else if (kind === 0x03) {
            // global: valtype + mutability
            off++; // valtype
            off++; // mutability
          } else if (kind === 0x04) {
            // tag: attribute + typeidx
            off++; // attribute
            readU32(); // typeidx
          }
        }
        // Imports parsed — no later section matters for state types.
        return;
      }
      off = sectionEnd;
    }
  } catch {
    // Leave stateWasmTypes as-is; stateDefaultFor's i32 fallback is safe.
  }
}

// render_lists:begin host-imports
// The host imports a module can declare: one row of HOST_IMPORTS in
// vera/builtins.py each, its name, its family, and how a declared
// import names an instance of it ("" for none; "k", "v", "kv" or
// "e" for a Map or Set row named by its key, value or element tag, as
// `map_insert$ks_vi`; "cell" for a State row named by its cell, as
// `state_get_Int`).  scripts/render_lists.py writes this block.
const HOST_IMPORT_ROWS = new Map([
  ["args", "io", ""],
  ["exit", "io", ""],
  ["get_env", "io", ""],
  ["print", "io", ""],
  ["read_bytes", "io", ""],
  ["read_char", "io", ""],
  ["read_file", "io", ""],
  ["read_line", "io", ""],
  ["sleep", "io", ""],
  ["stderr", "io", ""],
  ["time", "io", ""],
  ["write_bytes", "io", ""],
  ["write_file", "io", ""],
  ["md_extract_code_blocks", "md", ""],
  ["md_has_code_block", "md", ""],
  ["md_has_heading", "md", ""],
  ["md_parse", "md", ""],
  ["md_render", "md", ""],
  ["regex_find", "regex", ""],
  ["regex_find_all", "regex", ""],
  ["regex_match", "regex", ""],
  ["regex_replace", "regex", ""],
  ["decimal_abs", "decimal", ""],
  ["decimal_add", "decimal", ""],
  ["decimal_compare", "decimal", ""],
  ["decimal_div", "decimal", ""],
  ["decimal_eq", "decimal", ""],
  ["decimal_from_float", "decimal", ""],
  ["decimal_from_int", "decimal", ""],
  ["decimal_from_string", "decimal", ""],
  ["decimal_mul", "decimal", ""],
  ["decimal_neg", "decimal", ""],
  ["decimal_round", "decimal", ""],
  ["decimal_sub", "decimal", ""],
  ["decimal_to_float", "decimal", ""],
  ["decimal_to_string", "decimal", ""],
  ["host_decref_handle", "wrap", ""],
  ["json_parse", "json", ""],
  ["json_stringify", "json", ""],
  ["html_parse", "html", ""],
  ["html_to_string", "html", ""],
  ["html_query", "html", ""],
  ["html_text", "html", ""],
  ["http_get", "http", ""],
  ["http_post", "http", ""],
  ["async_http_get", "async", ""],
  ["async_http_post", "async", ""],
  ["async_await", "async", ""],
  ["inference_complete", "inference", ""],
  ["db_query", "db", ""],
  ["db_execute", "db", ""],
  ["random_int", "random", ""],
  ["random_float", "random", ""],
  ["random_bool", "random", ""],
  ["log", "math", ""],
  ["log2", "math", ""],
  ["log10", "math", ""],
  ["sin", "math", ""],
  ["cos", "math", ""],
  ["tan", "math", ""],
  ["asin", "math", ""],
  ["acos", "math", ""],
  ["atan", "math", ""],
  ["atan2", "math", ""],
  ["hash_key", "hash", ""],
  ["contract_fail", "contract", ""],
  ["trap", "trap", ""],
  ["state_get", "state", "cell"],
  ["state_put", "state", "cell"],
  ["state_push", "state", "cell"],
  ["state_pop", "state", "cell"],
].map(([name, family, instance]) => [name, { name, family, instance }]));
// render_lists:end host-imports

/**
 * The registry row a declared import is an instance of, or undefined: the
 * row's own name, an instance's (`map_insert$ks_vi`), or a State cell's, the
 * row's name and the cell's type (`state_get_Int`), as `host_import` reads
 * them in vera/builtins.py.
 *
 * @param {string} name A `vera` import's name.
 */
function hostImportRow(name) {
  const row = HOST_IMPORT_ROWS.get(name.split('$')[0]);
  if (row !== undefined) return row;
  for (const candidate of HOST_IMPORT_ROWS.values()) {
    if (candidate.instance === 'cell' && name.startsWith(`${candidate.name}_`)) {
      return candidate;
    }
  }
  return undefined;
}

/**
 * The imports that serve a built-in whose result type has a failure value,
 * and that value: `vera.builtins.host_failure` of each registry row, which
 * `tests/test_host_boundary_1502.py` holds this table to (#1502).
 */
const FAILURE_VALUED = new Map([
  ["md_parse", "Err"],
  ["regex_find", "Err"],
  ["regex_find_all", "Err"],
  ["regex_match", "Err"],
  ["regex_replace", "Err"],
  ["decimal_div", "None"],
  ["decimal_from_string", "None"],
  ["json_parse", "Err"],
  ["html_parse", "Err"],
]);

/**
 * How V8 words a `RangeError` for an allocation it could not make, the
 * engine's `MemoryError`: a string, an array, a buffer or a BigInt past
 * what it will allocate.  Any other `RangeError` (an argument out of range)
 * is not about memory.
 */
const ALLOCATION_FAILED =
  /invalid string length|invalid array length|invalid typed array length|allocation failed|out of memory|maximum bigint size/i;

/**
 * The failure message for an error `builtin`'s binding threw on its input:
 * the built-in, then what about the input this host could not process: the
 * sentences `vera.runtime.boundary.refusal_message` gives for the same causes.
 */
function refusalMessage(builtin, e) {
  let why;
  if (e instanceof RangeError && /call stack/i.test(String(e.message))) {
    why = 'it is nested more deeply than this host can follow';
  } else if (e instanceof ShadowStackOverflow) {
    why = 'it holds more values at once than this host can keep reachable';
  } else if (e instanceof RangeError && ALLOCATION_FAILED.test(String(e.message))) {
    why = 'it needs more memory than this host can allocate';
  } else {
    why = "this host's implementation failed on it";
  }
  return `${builtin} cannot process this input on this host: ${why}`;
}

/**
 * The rule at the host boundary (spec §12.7.4, #1502): `fn`, the binding of
 * a failure-valued import, returning the failure value for any error it
 * throws on its input, around the whole call, with the shadow stack restored
 * to where it stood at the call.  The runtime's own trap types, a nested
 * guest trap or exception, a `HostRefusal` and a `RuntimeInvariantError`
 * leave it as they entered.
 * `vera.runtime.boundary.failure_valued` on the Python host.
 */
function failureValued(builtin, failure, fn) {
  return (...args) => {
    const sp = wasm && rt('gc_sp') ? rt('gc_sp').value : null;
    try {
      return fn(...args);
    } catch (e) {
      if (e instanceof VeraTrap || e instanceof VeraExit || e instanceof HostRefusal
          || e instanceof RuntimeInvariantError || e instanceof WebAssembly.RuntimeError
          || (typeof WebAssembly.Exception === 'function' && e instanceof WebAssembly.Exception)) {
        throw e;
      }
      if (sp !== null) rt('gc_sp').value = sp;
      return failure === 'None'
        ? allocOptionNone()
        : allocResultErrString(refusalMessage(builtin, e));
    }
  };
}

function buildImportObject(module, moduleBytes) {
  const imports = { vera: {} };
  const needed = new Set();

  for (const imp of WebAssembly.Module.imports(module)) {
    if (imp.module === 'vera') needed.add(imp.name);
  }

  // #920: learn each State<T> cell's WASM value type from the module's own
  // import declarations, so the default cell value matches the native host.
  if (moduleBytes) recordStateWasmTypes(moduleBytes);

  // IO bindings
  for (const [name, fn] of Object.entries(IO_BINDINGS)) {
    if (needed.has(name)) imports.vera[name] = fn;
  }

  // Contract fail
  if (needed.has('contract_fail')) {
    imports.vera.contract_fail = hostContractFail;
  }

  // #1479: the one trap signal every named check (and the allocator) calls
  if (needed.has('trap')) {
    imports.vera.trap = hostTrap;
  }

  // #1736: the key a String-keyed Map's or Set's hash draws
  if (needed.has('hash_key')) {
    imports.vera.hash_key = hostHashKey;
  }

  // State<T> bindings — dynamically created from import names.
  // stateCells[key] is a stack; top is the active cell for the current handler.
  for (const name of needed) {
    const getMatch = name.match(/^state_get_(.+)$/);
    if (getMatch) {
      const key = getMatch[1];
      if (!(key in stateCells)) {
        stateCells[key] = [stateDefaultFor(key)];
      }
      imports.vera[name] = () => stateCells[key][stateCells[key].length - 1];
    }
    const putMatch = name.match(/^state_put_(.+)$/);
    if (putMatch) {
      const key = putMatch[1];
      if (!(key in stateCells)) {
        stateCells[key] = [stateDefaultFor(key)];
      }
      imports.vera[name] = (val) => { stateCells[key][stateCells[key].length - 1] = val; };
    }
    const pushMatch = name.match(/^state_push_(.+)$/);
    if (pushMatch) {
      const key = pushMatch[1];
      const def = stateDefaultFor(key);
      if (!(key in stateCells)) {
        stateCells[key] = [def];
      }
      imports.vera[name] = () => { stateCells[key].push(def); };
    }
    const popMatch = name.match(/^state_pop_(.+)$/);
    if (popMatch) {
      const key = popMatch[1];
      if (!(key in stateCells)) {
        stateCells[key] = [stateDefaultFor(key)];
      }
      imports.vera[name] = () => { if (stateCells[key].length > 1) stateCells[key].pop(); };
    }
  }

  // Markdown bindings
  for (const [name, fn] of Object.entries(MD_BINDINGS)) {
    if (needed.has(name)) imports.vera[name] = fn;
  }

  // Regex bindings
  for (const [name, fn] of Object.entries(REGEX_BINDINGS)) {
    if (needed.has(name)) imports.vera[name] = fn;
  }

  // #573: host_decref_handle is called from Phase 2c of $gc_collect for
  // every wrapper-ADT object that became unmarked: Decimal (kind=3), which
  // keeps the value-typed JS store, and a fused-async future (kind=4).  A
  // Map or Set is a plain heap object of the module's own (#1676).
  imports.vera.host_decref_handle = (kind, handle) => {
    if (kind === 3) {
      decimalStore.delete(handle);
    } else if (kind === 4) {
      // #841: fused-async Future whose wrapper became unreachable
      // without being awaited — evict the buffered outcome.
      futureStore.delete(handle);
    }
    // Unknown kinds: silent no-op.
  };


  // #573 wrapper-ADT layout constants (must match
  // vera/wasm/calls_containers.py).
  const _DECIMAL_HANDLE_TAG = 0xFEEDC003 | 0;
  const _KIND_TO_TAG_JS = {
    3: _DECIMAL_HANDLE_TAG,
  };

  // wrapHandle(kind, rawHandle) — JS counterpart of `_wrap_handle`
  // in vera/runtime/heap.py.  Allocates a 12-byte wrapper ADT,
  // writes tag + handle, calls the exported $register_wrapper.
  // Used by decimal host helpers that have a raw handle and need to
  // lift it to a wrapper pointer before stuffing into an
  // Option<Decimal> Some payload.
  // Wrapper body layout (must match _WRAPPER_BODY_SIZE in
  // vera/runtime/heap.py and vera/wasm/calls_containers.py):
  //   +0  tag (i32)            [#573]
  //   +4  handle | 0x80000000  [#578 — bit-31 tag keeps it out
  //                             of the conservative GC scan]
  //   +8  0                    [Decimal is value-typed]
  function wrapHandle(kind, rawHandle) {
    const tag = _KIND_TO_TAG_JS[kind];
    if (tag === undefined) throw new RuntimeInvariantError(`#573: unknown wrap kind ${kind}`);
    const ptr = alloc(12);
    writeI32(ptr, tag);
    // #578: tag the handle with bit-31 so the conservative scan
    // never mistakes it for a heap pointer.  Matches the
    // WAT-emitted ``_emit_wrap_handle`` discipline.
    writeI32(ptr + 4, (rawHandle | 0x80000000) | 0);
    writeI32(ptr + 8, 0);
    // PR #707 review (silent-failure-hunter C2): symmetric with the
    // CLI-side ``_call_register_wrapper`` discipline.  A caller
    // reaching wrapHandle is building a Decimal wrapper — so the
    // wrap-table is required for Phase 2c reclamation.  If
    // ``register_wrapper`` isn't exported, the wrapper is allocated
    // and the decimalStore entry created but the wrap-table
    // registration is skipped → ``host_decref_handle`` never fires →
    // permanent decimalStore leak per write.  That's a build-config
    // bug; raise rather than silently leak.
    if (!wasm || typeof rt('register_wrapper') !== "function") {
      throw new RuntimeInvariantError(
        '#707 browser runtime: $register_wrapper not exported; ' +
        'module was built without wrap-table support but is trying ' +
        'to wrap a host handle.  Recompile with a Decimal in use.'
      );
    }
    rt('register_wrapper')(ptr, kind, rawHandle);
    return ptr;
  }

  // #1676: a Map is the module's own persistent trie (vera/wasm/hamt.py),
  // so the host never reads or writes its blocks.  It builds one with one
  // call of the module's map_from_arrays$ks_v<t> export, from a keys
  // array and a values array it writes, and reads one back with
  // map_keys$ks and map_values$v<t>, which return arrays in the map's
  // order (insertion order: a repeated key keeps its first position and
  // takes its last value).  <t> is 'b' for a Json value (a heap pointer)
  // and 's' for a String.  The module exports the three whenever it
  // declares a JSON or HTML import (vera.wasm.hamt.HOST_MAPS); the twins
  // of vera/runtime/heap.py's _alloc_map and _map_items.
  function mapExport(name) {
    const fn = wasm && wasm[name];
    if (typeof fn !== 'function') {
      throw new RuntimeInvariantError(
        '#1676 browser runtime: the module exports no ' + name +
        ', the function a host builds or reads a map through'
      );
    }
    return fn;
  }

  // The Map<String, V> of [key, value] pairs, in order: a value is a heap
  // pointer (vt 'b') or a JS string (vt 's').  Both arrays are rooted
  // before the first pair is written, and each string lands in its array
  // before the next allocation.
  function allocMapOf(pairs, vt) {
    const count = pairs.length;
    const build = mapExport('map_from_arrays$ks_v' + vt);
    if (count === 0) return build(0, 0, 0, 0);
    return gcGuard(() => {
      const keysPtr = alloc(count * 8);
      gcShadowPush(keysPtr);
      const valsPtr = alloc(count * (vt === 's' ? 8 : 4));
      gcShadowPush(valsPtr);
      for (let i = 0; i < count; i++) {
        const [kp, kl] = allocString(String(pairs[i][0]));
        writeI32(keysPtr + i * 8, kp);
        writeI32(keysPtr + i * 8 + 4, kl);
        if (vt === 's') {
          const [vp, vl] = allocString(String(pairs[i][1]));
          writeI32(valsPtr + i * 8, vp);
          writeI32(valsPtr + i * 8 + 4, vl);
        } else {
          writeI32(valsPtr + i * 4, pairs[i][1]);
        }
      }
      return build(keysPtr, count, valsPtr, count);
    });
  }

  // The [key, value] pairs of the Map<String, V> at mapPtr, in its order:
  // a String value (vt 's') as a JS string, a heap value (vt 'b') as its
  // pointer.  The caller keeps mapPtr rooted; each array the module
  // returns is read before the next call can collect it.
  function mapEntries(mapPtr, vt) {
    // Each export allocates (#1676): the map, and the keys array the first
    // returns, stay rooted across both calls; whatever else reaches the
    // map is its reader's to root (``gcRooted`` at each entry point).
    return gcGuard(() => {
      gcShadowPush(mapPtr);
      const [kp, count] = mapExport('map_keys$ks')(mapPtr);
      gcShadowPush(kp);
      const keys = [];
      for (let i = 0; i < count; i++) {
        keys.push(readString(readI32(kp + i * 8), readI32(kp + i * 8 + 4)));
      }
      const [vp] = mapExport('map_values$v' + vt)(mapPtr);
      const pairs = [];
      for (let i = 0; i < count; i++) {
        const v = vt === 's'
          ? readString(readI32(vp + i * 8), readI32(vp + i * 8 + 4))
          : readI32(vp + i * 4) >>> 0;
        pairs.push([keys[i], v]);
      }
      return pairs;
    });
  }

  // ── Decimal host imports ──────────────────────────────────────
  // JS lacks a native Decimal, so this is an exact scaled-BigInt
  // engine giving the results the Python runtime's ``decimal.Decimal``
  // gives (spec §9.7.2, #1978): addition, subtraction, multiplication,
  // negation and absolute value exact, division to 28 significant
  // digits, a tie away from zero.  It matches the
  // ``vera/runtime/decimal.py`` host op-for-op — arithmetic, division,
  // rounding, comparison, string form, and the two refusals — so
  // ``decimal_compare`` / ``decimal_eq`` can never contradict each
  // other (the #856 self-contradiction: the old engine routed through
  // JS ``Number`` for compare/arithmetic while ``eq`` string-compared).
  //
  // Value model: ``{sign: 0|1, coeff: BigInt >= 0, exp: BigInt}`` with
  // value = (-1)^sign * coeff * 10^exp — the same digits/sign/exponent
  // triple as Python's ``Decimal.as_tuple()``.  The exponent is a BigInt
  // because the range a Decimal holds (DEC_EMIN..DEC_EMAX, about ±10^18)
  // is past a Number's exact integers (2^53).  The store keeps the
  // *canonical* string form (``decToString`` output), so every op reads
  // back a losslessly-parseable operand and every producer stores a
  // Python-identical rendering.  No Decimal is a NaN or an infinity:
  // ``decimal_from_string`` rejects them and ``decimal_from_float``
  // refuses a non-finite argument before this host is called.
  const DEC_PREC = 28n;
  // The adjusted-exponent range a Decimal holds (spec §9.7.2): the Python
  // host's library range, MIN_EMIN..MAX_EMAX.  A result outside it is
  // refused with decRangeMessage, the message the Python host gives.
  const DEC_EMAX = 999999999999999999n;
  const DEC_EMIN = -999999999999999999n;
  const decRangeMessage = (op) =>
    `${op}: the result's exponent is outside the range a Decimal holds ` +
    `(its adjusted exponent must be between ${DEC_EMIN} and ${DEC_EMAX}, ` +
    "spec §9.7.2)";
  const decDigitsMessage = (op) =>
    `${op}: the exact result has more digits than this host can hold ` +
    "(spec §9.7.2)";
  const DEC_RE = /^([+-]?)(\d*)(?:\.(\d*))?(?:[eE]([+-]?\d+))?$/;

  // The whitespace §9.7.2 states, rather than whatever the host's own
  // trim happens to take (#1303 review).  ``String.prototype.trim``
  // strips U+FEFF and every Unicode space separator but NOT
  // U+001C..U+001F or U+0085, while the reference host's ``str.strip``
  // does the opposite on both counts — so the accepted domain diverged
  // in both directions.  This is the set ``is_whitespace`` already
  // states: tab, LF, VT, FF, CR, space.  Mirrors _ASCII_WS in
  // vera/runtime/decimal.py.
  const DEC_WS = /^[\t\n\v\f\r ]+|[\t\n\v\f\r ]+$/g;
  const decStripWs = (str) => str.replace(DEC_WS, "");

  function decNumDigits(n) {
    return n === 0n ? 1 : n.toString().length;
  }

  // Parse a (canonical or user) decimal string to the value model.
  // Returns null on malformed input.
  function decParse(str) {
    const m = decStripWs(str).match(DEC_RE);
    if (!m) return null;
    const intPart = m[2] || "";
    const fracPart = m[3] || "";
    if (intPart === "" && fracPart === "") return null;
    const sign = m[1] === "-" ? 1 : 0;
    let coeffStr = intPart + fracPart;
    let exp = -BigInt(fracPart.length);
    if (m[4] !== undefined) exp += BigInt(m[4]);
    coeffStr = coeffStr.replace(/^0+(?=\d)/, "");
    return { sign, coeff: BigInt(coeffStr), exp };
  }

  // Spec §9.7.2 exponent bound for decimal_from_string acceptance: the
  // literal exponent token must satisfy |exp| <= 999999 (the context's
  // Emax/Emin floor already cited by the decimal_round Overflow
  // fallback — a literal outside it could never participate in any
  // operation without overflowing).  Checked on the token STRING before
  // any numeric conversion: parseInt silently ROUNDS above
  // Number.MAX_SAFE_INTEGER ("1e9007199254740993" parsed as ...992
  // while Python stored it exactly — CR finding 3518083324).  This
  // bound applies to decimal_from_string ONLY, not decParse: a stored
  // canonical string can legitimately carry an adjusted-exponent token
  // of -1000000 (a 999999 token plus a long fraction), and decimalGet
  // must keep round-tripping those.
  function decExpTokenInRange(str) {
    const m = decStripWs(str).match(DEC_RE);
    if (!m || m[4] === undefined) return true;
    const digits = m[4].replace(/^[+-]/, "").replace(/^0+(?=\d)/, "");
    return digits.length <= 6;  // 6 digits: at most 999999
  }

  // Render to Python's to-sci-string form (plain when exp <= 0 and the
  // adjusted exponent >= -6, else scientific ``d.ddddE±n``).
  function decToString(d) {
    const sgn = d.sign ? "-" : "";
    // ``decChecked`` leaves the coefficient's text on the value it checked.
    const digits = d.digits ?? d.coeff.toString();
    const numDig = digits.length;
    const adj = d.exp + BigInt(numDig) - 1n;
    if (d.exp <= 0n && adj >= -6n) {
      if (d.exp === 0n) return sgn + digits;
      // Here -numDig - 5 <= exp < 0, so the point's place is a small Number.
      const pointPos = numDig + Number(d.exp);
      if (pointPos > 0) {
        return sgn + digits.slice(0, pointPos) + "." + digits.slice(pointPos);
      }
      return sgn + "0." + "0".repeat(-pointPos) + digits;
    }
    const mant = numDig === 1 ? digits : digits[0] + "." + digits.slice(1);
    return sgn + mant + "E" + (adj >= 0n ? "+" : "-") + (adj < 0n ? -adj : adj).toString();
  }

  // Round a value's coefficient to at most ``prec`` significant digits,
  // a tie away from zero (ROUND_HALF_UP on the magnitude): division's
  // rounding, the one operation that rounds, with the tie rule ``round``
  // and ``decimal_round`` take (spec §9.7.2).
  function decRoundToPrec(d, prec) {
    const nd = decNumDigits(d.coeff);
    if (BigInt(nd) <= prec) return d;
    const drop = BigInt(nd) - prec;
    const pow = 10n ** drop;
    const q = d.coeff / pow;
    const r = d.coeff % pow;
    // ``pow`` is a power of ten past 1, so half of it is exact: a
    // remainder of half or more rounds the magnitude up.
    let coeff = 2n * r >= pow ? q + 1n : q;
    let exp = d.exp + drop;
    if (decNumDigits(coeff) > Number(prec)) { coeff /= 10n; exp += 1n; }
    return { sign: d.sign, coeff, exp };
  }

  function decIsZero(d) { return d.coeff === 0n; }

  // The exponent of a value's first digit (a zero's own exponent).
  function decAdjusted(d) { return d.exp + BigInt(decNumDigits(d.coeff)) - 1n; }

  // ``compute()``'s result, or the digits refusal where the engine has no
  // room for a BigInt it builds (a RangeError that is not the call stack's).
  function decWithRoom(op, compute) {
    try {
      return compute();
    } catch (e) {
      if (e instanceof RangeError && !/call stack/i.test(String(e.message))) {
        throw new HostRefusal(decDigitsMessage(op));
      }
      throw e;
    }
  }

  // ``compute()``'s result where a Decimal holds it, else the operation's
  // named refusal, the Python host's message: an adjusted exponent outside
  // DEC_EMIN..DEC_EMAX, or a result wider than a BigInt this engine can
  // build (V8 throws a RangeError past 2^30 bits).  Never the engine's own
  // error (#1978).
  // The coefficient's decimal text counts its digits here, and is kept on
  // the (fresh) result as ``digits`` so ``decToString`` does not convert the
  // same BigInt again: at a million digits each conversion is most of the
  // operation's time.
  function decChecked(op, compute) {
    const d = decWithRoom(op, compute);
    const digits = d.coeff.toString();
    const adj = d.exp + BigInt(digits.length) - 1n;
    if (adj > DEC_EMAX || adj < DEC_EMIN) throw new HostRefusal(decRangeMessage(op));
    d.digits = digits;
    return d;
  }

  // Exact: the coefficients aligned to the smaller exponent.  A zero is
  // not scaled, so a zero's exponent never asks for a power of ten.
  function decAdd(a, b) {
    const minExp = a.exp < b.exp ? a.exp : b.exp;
    const ca = a.coeff === 0n ? 0n : a.coeff * 10n ** (a.exp - minExp);
    const cb = b.coeff === 0n ? 0n : b.coeff * 10n ** (b.exp - minExp);
    let sum = (a.sign ? -ca : ca) + (b.sign ? -cb : cb);
    let sign;
    if (sum < 0n) { sign = 1; sum = -sum; }
    else if (sum > 0n) { sign = 0; }
    // Exact-zero sum: negative iff BOTH operands negative (ROUND_HALF_EVEN).
    else { sign = (a.sign === 1 && b.sign === 1) ? 1 : 0; }
    return { sign, coeff: sum, exp: minExp };
  }

  function decSub(a, b) {
    // subtract = add(a, copy_negate(b)); copy_negate flips the sign bit
    // even on zero (unlike decNeg, which canonicalises -0 to +0).
    return decAdd(a, { sign: b.sign ? 0 : 1, coeff: b.coeff, exp: b.exp });
  }

  function decMul(a, b) {
    return { sign: a.sign ^ b.sign, coeff: a.coeff * b.coeff, exp: a.exp + b.exp };
  }

  // Division mirroring Python __truediv__ (prec 28, HALF_UP,
  // ideal-exponent trailing-zero trimming).  Returns null on x/0.
  function decDiv(a, b) {
    if (decIsZero(b)) return null;
    const sign = a.sign ^ b.sign;
    if (decIsZero(a)) return { sign, coeff: 0n, exp: a.exp - b.exp };
    const shiftAmt =
      decNumDigits(b.coeff) - decNumDigits(a.coeff) + Number(DEC_PREC) + 1;
    let exp = (a.exp - b.exp) - BigInt(shiftAmt);
    let coeff, rem;
    if (shiftAmt >= 0) {
      const scaled = a.coeff * 10n ** BigInt(shiftAmt);
      coeff = scaled / b.coeff;
      rem = scaled % b.coeff;
    } else {
      const divisor = b.coeff * 10n ** BigInt(-shiftAmt);
      coeff = a.coeff / divisor;
      rem = a.coeff % divisor;
    }
    if (rem !== 0n) {
      // Guard digit so the final round sees no false tie.
      if (coeff % 5n === 0n) coeff += 1n;
    } else {
      // Exact quotient: reduce toward the ideal exponent (expA - expB).
      const idealExp = a.exp - b.exp;
      while (exp < idealExp && coeff % 10n === 0n) { coeff /= 10n; exp += 1n; }
    }
    return decRoundToPrec({ sign, coeff, exp }, DEC_PREC);
  }

  function decNegVal(d) {
    // User-facing negate, exact (#1978): a zero comes back without a sign,
    // as Python's unary minus gives it.
    if (decIsZero(d)) return { sign: 0, coeff: 0n, exp: d.exp };
    return { sign: d.sign ? 0 : 1, coeff: d.coeff, exp: d.exp };
  }

  function decAbsVal(d) {
    return { sign: 0, coeff: d.coeff, exp: d.exp };
  }

  // Exact numeric comparison: -1 / 0 / 1 (never routes through Number).
  // The first digits' places decide first, so two values far apart are
  // never aligned (``1E+10^17`` against ``2`` would ask for a BigInt of
  // 10^17 digits); where they agree, the exponents differ by less than
  // the coefficients' lengths.
  function decCompareVal(a, b) {
    const za = decIsZero(a), zb = decIsZero(b);
    if (za && zb) return 0;
    const sa = za ? 0 : (a.sign ? -1 : 1);
    const sb = zb ? 0 : (b.sign ? -1 : 1);
    if (sa !== sb) return sa < sb ? -1 : 1;
    if (sa === 0) return 0;
    const adjA = decAdjusted(a), adjB = decAdjusted(b);
    let mag;
    if (adjA !== adjB) {
      mag = adjA < adjB ? -1 : 1;
    } else {
      const minExp = a.exp < b.exp ? a.exp : b.exp;
      const ca = a.coeff * 10n ** (a.exp - minExp);
      const cb = b.coeff * 10n ** (b.exp - minExp);
      mag = ca < cb ? -1 : (ca > cb ? 1 : 0);
    }
    return sa > 0 ? mag : -mag;
  }

  // decimal_round(d, places) (spec §9.7.2, #1978): the multiple of
  // 10^-places nearest to d, a tie away from zero, for every places,
  // negative ones included (15 to -1 places is 20).  Exact BigInt
  // arithmetic on the coefficient, in no context, the same function as the
  // Python host's ``round_places`` (vera/runtime/decimal.py): a tie away
  // from zero rounds the magnitude up exactly where the remainder is at
  // least half the unit.  The result is written with ``places`` digits
  // after the point (none for a negative places) where that takes at most
  // DEC_PREC digits, counted from the first nonzero digit (from the units
  // digit for a zero), and otherwise keeps the exponent it has, the
  // operand's or -places where it rounded.  ``places`` is the i64 as a
  // BigInt and every step is BigInt, so an Int past 2^53 is not rounded
  // to a Number; the exponent returned is always one within DEC_PREC of
  // the operand's or of the rounding target, never -places itself where
  // that is far from both.
  function decRoundPlaces(d, places) {
    const target = -places;
    let coeff = d.coeff;
    let exp = d.exp;
    if (exp < target) {
      const drop = target - exp;
      if (drop > BigInt(decNumDigits(coeff))) {
        // Every digit dropped, and the remainder is below half the unit
        // (coeff < 10^digits <= 10^(drop-1)): the result is zero.  Short-
        // circuit before building the power.
        coeff = 0n;
      } else {
        const pow = 10n ** drop;
        const q = coeff / pow;
        if (2n * (coeff % pow) >= pow) {
          coeff = q + 1n;
        } else {
          coeff = q;
        }
      }
      exp = target;
    }
    const scale = places >= 0n ? target : 0n;
    if (coeff === 0n) {
      const written = 1n + (places > 0n ? places : 0n);
      return { sign: d.sign, coeff: 0n, exp: written <= DEC_PREC ? scale : exp };
    }
    const pad = exp - scale;
    if (BigInt(decNumDigits(coeff)) + pad <= DEC_PREC) {
      return { sign: d.sign, coeff: coeff * 10n ** pad, exp: scale };
    }
    return { sign: d.sign, coeff, exp };
  }

  // Convert an integer (may exceed Number range) to the canonical form.
  function decFromInt(v) {
    const bi = BigInt(v);
    return { sign: bi < 0n ? 1 : 0, coeff: bi < 0n ? -bi : bi, exp: 0n };
  }

  // Python ``str(float)`` over JS's shortest round-trip digits, so
  // ``decimal_from_float`` mirrors the Python host's ``Decimal(str(v))``
  // INCLUDING the exponent the float repr implies (``str(100.0)`` is
  // "100.0", exponent -1 — which then propagates through arithmetic:
  // from_float(100.0)*2 renders "200.0", not "200").  Rules (CPython
  // float_repr): fixed notation when -4 <= x < 16 (x = decimal exponent
  // of the shortest digits), integral values keep a trailing ".0";
  // otherwise scientific with the exponent zero-padded to >= 2 digits.
  // ``toExponential()`` with no argument returns exactly the shortest
  // uniquely-identifying digits, same as Python's repr digits.  ``v`` is
  // finite: ``decimal_from_float``'s precondition is checked in the module
  // before this host is called (spec §9.7.2).
  function pyFloatRepr(v) {
    if (v === 0) return Object.is(v, -0) ? "-0.0" : "0.0";
    const neg = v < 0;
    const [mant, expPart] = Math.abs(v).toExponential().split("e");
    const x = parseInt(expPart, 10);
    const digits = mant.replace(".", "");
    let s;
    if (x < -4 || x >= 16) {
      const m = digits.length === 1 ? digits : digits[0] + "." + digits.slice(1);
      const ea = Math.abs(x).toString();
      s = m + "e" + (x < 0 ? "-" : "+") + (ea.length < 2 ? "0" + ea : ea);
    } else if (x >= 0) {
      s = x + 1 >= digits.length
        ? digits + "0".repeat(x + 1 - digits.length) + ".0"
        : digits.slice(0, x + 1) + "." + digits.slice(x + 1);
    } else {
      s = "0." + "0".repeat(-x - 1) + digits;
    }
    return (neg ? "-" : "") + s;
  }

  const decimalStore = new Map();
  let decimalNextHandle = 1;
  // Store the CANONICAL string form so every op parses a lossless
  // operand and to_string matches Python exactly.
  function decimalAllocVal(d) {
    const h = decimalNextHandle++;
    decimalStore.set(h, decToString(d));
    return h;
  }
  // Read a stored handle back into the value model.  Every stored string
  // is canonical (decToString's), so it always parses.
  function decimalGet(h) {
    return decParse(decimalStored(h));
  }
  // The stored text handle `h` names.  A handle the store does not hold is
  // the runtime's own state, never the input: a `RuntimeInvariantError`,
  // which stops the program through decimal_div's failure-value boundary
  // rather than becoming its None, and never the text "undefined" (#1502;
  // the Python host's `_stored`).
  function decimalStored(h) {
    const s = decimalStore.get(h);
    if (s === undefined) {
      throw new RuntimeInvariantError(
        `the Decimal handle ${h} names no value in this host's store `
        + '(a runtime defect: please report it)');
    }
    return s;
  }

  if (needed.has("decimal_from_int")) {
    imports.vera.decimal_from_int = (v) => decimalAllocVal(decFromInt(v));
  }
  if (needed.has("decimal_from_float")) {
    // Mirrors the Python host's ``Decimal(str(v))`` byte-for-byte via
    // the pyFloatRepr port (Python float-repr formatting over the same
    // shortest digits).
    imports.vera.decimal_from_float = (v) =>
      decimalAllocVal(decParse(pyFloatRepr(v)));
  }
  if (needed.has("decimal_from_string")) {
    imports.vera.decimal_from_string = (ptr, len) => {
      const s = readString(ptr, len);
      // Exponent-token bound checked BEFORE the parse.  A coefficient past
      // the engine's largest BigInt is the digits refusal (spec §9.7.2).
      const d = decExpTokenInRange(s)
        ? decWithRoom("decimal_from_string", () => decParse(s))
        : null;
      if (d !== null) {
        // Store the canonical form so to_string matches Python exactly.
        const h = decimalAllocVal(d);
        // #573 phase 3: wrap before stuffing into Some.
        // GC-rooting (#706): root the wrapper across the Option alloc —
        // register_wrapper is not a mark root.
        const wrapperPtr = wrapHandle(3, h);
        return gcRooted(wrapperPtr, () => allocOptionSomeI32(wrapperPtr));
      }
      return allocOptionNone();
    };
  }
  if (needed.has("decimal_to_string")) {
    // A zero prints without a sign, its scale kept (spec §9.7.2, #1978):
    // the stored text of a negative zero is the zero's own after its "-".
    // The value keeps its sign (decimal_to_float reads the stored text).
    // The stored text is canonical (decToString), so a zero's coefficient
    // is the one digit `0`: the test reads the text, and a render never
    // converts a long coefficient to a BigInt.
    const NEGATIVE_ZERO = /^-0(?:\.0*)?(?:E[+-]\d+)?$/;
    imports.vera.decimal_to_string = (h) => {
      const s = decimalStored(h);
      return allocString(NEGATIVE_ZERO.test(s) ? s.slice(1) : s);
    };
  }
  if (needed.has("decimal_to_float")) {
    imports.vera.decimal_to_float = (h) => Number(decimalStored(h));
  }
  if (needed.has("decimal_add")) {
    imports.vera.decimal_add = (a, b) => decimalAllocVal(decChecked(
      "decimal_add", () => decAdd(decimalGet(a), decimalGet(b))));
  }
  if (needed.has("decimal_sub")) {
    imports.vera.decimal_sub = (a, b) => decimalAllocVal(decChecked(
      "decimal_sub", () => decSub(decimalGet(a), decimalGet(b))));
  }
  if (needed.has("decimal_mul")) {
    imports.vera.decimal_mul = (a, b) => decimalAllocVal(decChecked(
      "decimal_mul", () => decMul(decimalGet(a), decimalGet(b))));
  }
  if (needed.has("decimal_div")) {
    imports.vera.decimal_div = (a, b) => {
      // #573 phase 3: a, b are raw handles (the WASM-side
      // translator unwraps wrapper pointers).  Result is wrapped
      // here before stuffing into Some, matching the Python side.
      const da = decimalGet(a), db = decimalGet(b);
      if (decIsZero(db)) return allocOptionNone();  // division by zero
      const h = decimalAllocVal(decChecked("decimal_div", () => decDiv(da, db)));
      // GC-rooting (#706): root the wrapper across the Option alloc.
      const wrapperPtr = wrapHandle(3, h);
      return gcRooted(wrapperPtr, () => allocOptionSomeI32(wrapperPtr));
    };
  }
  if (needed.has("decimal_neg")) {
    imports.vera.decimal_neg = (h) => decimalAllocVal(decChecked(
      "decimal_neg", () => decNegVal(decimalGet(h))));
  }
  if (needed.has("decimal_compare")) {
    imports.vera.decimal_compare = (a, b) => {
      // Exact numeric comparison (never Number()): keeps compare and
      // eq consistent — both dispatch on the same value model.
      const c = decCompareVal(decimalGet(a), decimalGet(b));
      const tag = c < 0 ? 0 : c === 0 ? 1 : 2;
      return allocOrdering(tag);
    };
  }
  if (needed.has("decimal_eq")) {
    // Numeric equality (not string identity): "1.0" == "1".  Shares the
    // exact comparison with decimal_compare so they can never disagree.
    imports.vera.decimal_eq = (a, b) =>
      decCompareVal(decimalGet(a), decimalGet(b)) === 0 ? 1 : 0;
  }
  if (needed.has("decimal_round")) {
    imports.vera.decimal_round = (h, places) => decimalAllocVal(decChecked(
      "decimal_round", () => decRoundPlaces(decimalGet(h), BigInt(places))));
  }
  if (needed.has("decimal_abs")) {
    imports.vera.decimal_abs = (h) => decimalAllocVal(decChecked(
      "decimal_abs", () => decAbsVal(decimalGet(h))));
  }

  // ── Json host imports ────────────────────────────────────────
  // Json ADT is heap-allocated in WASM memory. Parse/stringify
  // are host imports; utility functions are compiled Vera source.

  // Write a JS value into WASM memory as a Json ADT, returns heap pointer.
  //
  // #1502: the twin of ``write_json`` (vera/wasm/json_serde.py).  The walk
  // is a loop over an explicit stack of the open arrays and objects, not a
  // recursion, so no depth ends it, and its roots live in ``roots`` (a
  // ``HostRoots``, a heap block), so no depth or width overflows the
  // shadow stack.  Each node roots its intermediates before any allocation
  // that could fire ``$gc_collect`` (#708) and releases them once it is
  // written, so the roots held are those of the path to the node being
  // written.  It allocates in the order the recursive walk did.  The
  // returned pointer is NOT rooted.
  function writeJson(roots, value) {
    const frames = [];
    let node = value;
    for (;;) {
      let ptr = -1;
      if (Array.isArray(node)) {
        // JArray(Array<Json>) — tag=4, i32_pair at offset 4, total=16;
        // the backing is rooted before the first member is written.
        const mark = roots.mark();
        const arrPtr = node.length > 0 ? roots.push(alloc(node.length * 4)) : 0;
        frames.push({ isObject: false, members: node, i: 0, first: arrPtr, second: 0, mark });
      } else if (node !== null && node !== undefined && typeof node === "object") {
        // JObject(Map<String, Json>) — tag=5.  #1293: the entry source is
        // a ``Map`` for anything ``parseJsonOrdered`` built, and iterating
        // one yields insertion order.  ``Object.entries`` is kept for a
        // plain object reaching here from somewhere else, but it is NOT
        // order-preserving — array-index keys come out first, ascending —
        // so nothing on the json_parse path may hand this branch one.
        // #1676: the map is the module's own, built by one call of
        // map_from_arrays$ks_vb from the keys array and the values array,
        // both rooted before the first member is written.
        const members = node instanceof Map ? [...node.entries()] : Object.entries(node);
        const mark = roots.mark();
        let keysPtr = 0;
        let valsPtr = 0;
        if (members.length > 0) {
          keysPtr = roots.push(alloc(members.length * 8));
          valsPtr = roots.push(alloc(members.length * 4));
        }
        frames.push({ isObject: true, members, i: 0, first: keysPtr, second: valsPtr, mark });
      } else {
        ptr = writeJsonLeaf(roots, node);
      }
      // Store each finished node in its parent, close each parent whose
      // last member it was, and find the next member to write.
      for (;;) {
        if (ptr >= 0) {
          if (frames.length === 0) return ptr;
          const top = frames[frames.length - 1];
          writeI32((top.isObject ? top.second : top.first) + top.i * 4, ptr);
          top.i += 1;
        }
        const top = frames[frames.length - 1];
        if (top.i < top.members.length) {
          if (top.isObject) {
            const [kp, kl] = allocString(String(top.members[top.i][0]));
            writeI32(top.first + top.i * 8, kp);
            writeI32(top.first + top.i * 8 + 4, kl);
            node = top.members[top.i][1];
          } else {
            node = top.members[top.i];
          }
          break;
        }
        frames.pop();
        if (top.isObject) {
          const wrapperPtr = roots.push(mapExport('map_from_arrays$ks_vb')(
            top.first, top.members.length, top.second, top.members.length));
          ptr = alloc(8);
          writeI32(ptr, 5);
          writeI32(ptr + 4, wrapperPtr);
        } else {
          ptr = alloc(16);
          writeI32(ptr, 4);
          writeI32(ptr + 4, top.first);
          writeI32(ptr + 8, top.members.length);
        }
        roots.release(top.mark);
      }
    }
  }

  // A JSON value with no members (null, a boolean, a number, a string;
  // anything else as its string), written and its pointer returned.
  function writeJsonLeaf(roots, value) {
    if (value === null || value === undefined) {
      // JNull — tag=0, total=8
      const ptr = alloc(8);
      writeI32(ptr, 0);
      return ptr;
    }
    if (typeof value === "boolean") {
      // JBool(Bool) — tag=1, i32 at offset 4, total=8
      const ptr = alloc(8);
      writeI32(ptr, 1);
      writeI32(ptr + 4, value ? 1 : 0);
      return ptr;
    }
    if (typeof value === "number") {
      // JNumber(Float64) — tag=2, f64 at offset 8, total=16
      const ptr = alloc(16);
      writeI32(ptr, 2);
      writeF64(ptr + 8, value);
      return ptr;
    }
    // JString(String) — tag=3, i32_pair at offset 4, total=16; anything
    // else as its string.  #708: the body is allocated first and rooted
    // across ``allocString``, which can fire ``$gc_collect``.
    const mark = roots.mark();
    const ptr = roots.push(alloc(16));
    writeI32(ptr, 3);
    const [sp, sl] = allocString(typeof value === "string" ? value : String(value));
    writeI32(ptr + 4, sp);
    writeI32(ptr + 8, sl);
    roots.release(mark);
    return ptr;
  }

  // Read a Json ADT from WASM memory back to a JS value.  A JObject
  // decodes to a ``Map``, never to an ordinary object, because an
  // ordinary object cannot carry two things the Json ADT does (#1293):
  //
  //   * Key order.  ES OrdinaryOwnPropertyKeys lists array-index keys
  //     first, in ascending numeric order, so ``{"2":1,"1":2}`` comes
  //     back out as ``{"1":2,"2":1}`` — and insertion order is what the
  //     canonical form of spec §9.7.1 is, matching the reference host,
  //     whose ``dict`` preserves it for free.
  //   * A key literally named ``__proto__``.  ``obj["__proto__"] = v``
  //     runs Object.prototype's setter and creates no own property at
  //     all, so the field disappears from the output entirely.
  //
  // Both are silent, so the Map is not a stylistic preference: it is
  // the only JS shape that round-trips the ADT.
  function readJson(ptr) {
    // #1502: a loop over an explicit stack, not a recursion, so no depth
    // ends the read.  It visits the nodes in document order, and each
    // container is made with its members' places in order before any
    // member is read, so a Map keeps the ADT's order.
    const holder = [null];
    const pending = [[ptr, holder, 0]];
    while (pending.length > 0) {
      const [nodePtr, container, place] = pending.pop();
      const value = readJsonNode(nodePtr, pending);
      if (container instanceof Map) container.set(place, value);
      else container[place] = value;
    }
    return holder[0];
  }
  function readJsonNode(ptr, pending) {
    const tag = readI32(ptr);
    if (tag === 0) return null;
    if (tag === 1) return readI32(ptr + 4) !== 0;
    if (tag === 2) return readF64(ptr + 8);
    if (tag === 3) return readString(readI32(ptr + 4), readI32(ptr + 8));
    if (tag === 4) {
      const arrPtr = readI32(ptr + 4);
      const arrLen = readI32(ptr + 8);
      const result = new Array(arrLen).fill(null);
      for (let i = arrLen - 1; i >= 0; i--) {
        pending.push([readI32(arrPtr + i * 4), result, i]);
      }
      return result;
    }
    if (tag === 5) {
      // #1676: the i32 at +4 is the module's own Map<String, Json>, read
      // through its map_keys$ks and map_values$vb in the map's order,
      // which is the ADT's order; the values are i32 Json heap pointers.
      const result = new Map();
      const entries = [...mapEntries(readI32(ptr + 4), 'b')];
      for (const [k] of entries) result.set(k, null);
      for (let i = entries.length - 1; i >= 0; i--) {
        pending.push([entries[i][1], result, entries[i][0]]);
      }
      return result;
    }
    console.warn(`readJson: unknown tag ${tag} at pointer ${ptr}; possible memory corruption`);
    return null;
  }

  // Re-read JSON text into a tree whose objects are ``Map``s (#1293).
  //
  // ``JSON.parse`` cannot produce one: its objects are ordinary, so by
  // the time any code sees the result the key order of spec §9.7.1 is
  // already gone (array-index keys hoisted to the front, ascending) and
  // a ``__proto__`` key has become a prototype write.  The caller runs
  // ``JSON.parse`` first and only reaches this scanner on text that
  // parse ACCEPTED, which is what keeps the two implementations from
  // disagreeing about what valid JSON is: the accept/reject decision
  // and its Err message stay ECMAScript's, and so does every *leaf*
  // value — each string and number is handed back to ``JSON.parse`` on
  // its own slice rather than decoded a second way.  This scanner only
  // finds token boundaries and builds containers, so a throw from it is
  // an internal bug, not bad input.
  function parseJsonOrdered(text) {
    let i = 0;
    const fail = (what) => {
      throw new RuntimeInvariantError(
        `json_parse: ${what} at offset ${i}, in text JSON.parse accepted ` +
        `— the order-preserving re-scan disagrees with JSON.parse`
      );
    };
    const skipWs = () => {
      while (i < text.length) {
        const c = text.charCodeAt(i);
        // RFC 8259 §2 whitespace: space, tab, LF, CR.
        if (c === 0x20 || c === 0x09 || c === 0x0a || c === 0x0d) i++;
        else break;
      }
    };
    const scanString = () => {
      const start = i;
      i++;                                   // opening quote
      for (;;) {
        if (i >= text.length) fail("unterminated string");
        const c = text[i];
        if (c === "\\") { i += 2; continue; }
        i++;
        if (c === '"') break;
      }
      return JSON.parse(text.slice(start, i));
    };
    const scanNumber = () => {
      const start = i;
      while (i < text.length && "+-0123456789.eE".includes(text[i])) i++;
      if (i === start) fail("expected a value");
      return JSON.parse(text.slice(start, i));
    };
    // #1502: a loop over an explicit stack of the open arrays and
    // objects, not a recursion, so no depth of nesting ends the scan.
    const readKey = (open) => {
      skipWs();
      if (text[i] !== '"') fail("expected a key");
      open.key = scanString();
      skipWs();
      if (text[i] !== ":") fail("expected ':'");
      i++;
    };
    const scanValue = () => {
      const open = [];
      for (;;) {
        skipWs();
        if (i >= text.length) fail("unexpected end of input");
        const c = text[i];
        let value;
        if (c === "{") {
          i++;
          // A Map, so the order below is the document's.  A repeated key
          // keeps its FIRST position and its LAST value, which is what a
          // Python dict does on the reference host — and what JSON.parse
          // does here, so the two agree on the duplicate case too.
          const out = new Map();
          skipWs();
          if (text[i] === "}") {
            i++;
            value = out;
          } else {
            const container = { out, isObject: true, key: null };
            open.push(container);
            readKey(container);
            continue;
          }
        } else if (c === "[") {
          i++;
          const out = [];
          skipWs();
          if (text[i] === "]") {
            i++;
            value = out;
          } else {
            open.push({ out, isObject: false, key: null });
            continue;
          }
        } else if (c === '"') {
          value = scanString();
        } else if (text.startsWith("true", i)) {
          i += 4; value = true;
        } else if (text.startsWith("false", i)) {
          i += 5; value = false;
        } else if (text.startsWith("null", i)) {
          i += 4; value = null;
        } else {
          value = scanNumber();
        }
        // Store the finished value in the container it is a member of,
        // close each container it ends, and find the next member.
        for (;;) {
          if (open.length === 0) return value;
          const top = open[open.length - 1];
          if (top.isObject) top.out.set(top.key, value);
          else top.out.push(value);
          skipWs();
          if (text[i] === ",") {
            i++;
            if (top.isObject) readKey(top);
            break;
          }
          if (text[i] === (top.isObject ? "}" : "]")) {
            i++;
            open.pop();
            value = top.out;
            continue;
          }
          fail(top.isObject ? "expected ',' or '}'" : "expected ',' or ']'");
        }
      }
    };
    const value = scanValue();
    skipWs();
    if (i !== text.length) fail("trailing text");
    return value;
  }

  // Serialize a value ``readJson`` produced into canonical JSON text
  // (spec §9.7.1) — the JS twin of ``dumps_canonical`` in
  // ``vera/wasm/json_serde.py``, kept structurally parallel to it.
  //
  // ``JSON.stringify`` cannot do this job any more: it does not know
  // about ``Map``, and its ordinary-object enumeration is where the key
  // order was being lost.  Leaf rendering is still ECMAScript's —
  // strings through ``JSON.stringify``, finite numbers through
  // ``String``, which IS the Number::toString that JSON.stringify would
  // have used — so the canonical form is unchanged for every value that
  // was already coming out right.
  //
  // Anything outside ``readJson``'s range raises rather than being
  // coerced, matching ``dumps_canonical``'s TypeError: a value that is
  // not a Json value means the ADT walk went wrong, and a
  // plausible-looking string would hide it.
  function stringifyCanonical(value) {
    const parts = [];
    // #1502: a loop over an explicit stack, not a recursion, so no depth
    // ends the walk.  What is still to be written, last first: a value as
    // ``[false, value]``, punctuation and keys as ``[true, text]``.
    const pending = [[false, value]];
    while (pending.length > 0) {
      const [isText, node] = pending.pop();
      if (isText) { parts.push(node); continue; }
      if (node === null) { parts.push("null"); continue; }
      if (node === true) { parts.push("true"); continue; }
      if (node === false) { parts.push("false"); continue; }
      if (typeof node === "number") {
        // RFC 8259 has no NaN and no Infinity, so there is no right
        // value to return for one — only a right way to fail.  Bare
        // JSON.stringify writes "null", swapping a value the format
        // cannot carry for a different, perfectly valid one that no
        // later consumer can distinguish from a genuine null.  The
        // reference runtime has always refused; this refuses with the
        // same sentence (#1293).
        if (!Number.isFinite(node)) {
          throw new Error(
            `json_stringify: ${String(node)} is not representable in JSON ` +
            `— RFC 8259 has no NaN or Infinity.  Guard with float_is_nan ` +
            `/ float_is_infinite before serialising.`
          );
        }
        parts.push(String(node));
        continue;
      }
      if (typeof node === "string") { parts.push(JSON.stringify(node)); continue; }
      if (Array.isArray(node)) {
        parts.push("[");
        pending.push([true, "]"]);
        for (let i = node.length - 1; i >= 0; i--) {
          pending.push([false, node[i]]);
          if (i) pending.push([true, ","]);
        }
        continue;
      }
      if (node instanceof Map) {
        parts.push("{");
        pending.push([true, "}"]);
        const entries = [...node];
        for (let i = entries.length - 1; i >= 0; i--) {
          pending.push([false, entries[i][1]]);
          pending.push([true, JSON.stringify(String(entries[i][0])) + ":"]);
          if (i) pending.push([true, ","]);
        }
        continue;
      }
      throw new RuntimeInvariantError(
        `json_stringify: readJson produced ${typeof node}, which is not a ` +
        `Json value; the ADT walk is wrong`
      );
    }
    return parts.join("");
  }

  // ── json_parse's accept domain (spec §9.7.1) ──────────────────
  //
  // ``json_parse`` accepts exactly RFC 8259-valid text that decodes to
  // finite numbers and strings of Unicode scalar values; everything
  // else is a handled Err, identically on both hosts, at the parse.  The domain is Vera's
  // own, not whatever the host parser happens to implement — so each
  // exclusion needs an explicit gate on the side whose parser does not
  // already enforce it.
  //
  //   * the bare JavaScript constants: ``JSON.parse`` refuses them for
  //     free here, where Python's ``json.loads`` does not — which is
  //     what the reference host's ``parse_constant`` hook is for.  The
  //     only work on this side is naming the refusal in the shared
  //     sentence rather than in ECMAScript's syntax message.
  //   * a lone-surrogate escape, and a number that overflows to an
  //     infinity: BOTH parsers accept these texts, so both gates are
  //     this host's to enforce as much as the reference host's, and
  //     both are decided on the decoded value by one walk.
  //
  // All three sentences are hand-copied from ``vera/wasm/json_serde.py``
  // (``non_finite_parse_message`` / ``lone_surrogate_message`` /
  // ``non_finite_number_message``) and held against those originals by
  // tests/test_browser.py.

  const NON_FINITE_TOKENS = ["-Infinity", "Infinity", "NaN"];

  function nonFiniteParseMessage(name) {
    return (
      `json_parse: ${name} is not valid JSON — RFC 8259 has no NaN or ` +
      `Infinity.  json_parse accepts RFC 8259 text only, not the ` +
      `JavaScript constants: quote the value as a string, or write null.`
    );
  }

  function nonFiniteNumberMessage(name) {
    return (
      `json_parse: a number in the text overflows to ${name}, which JSON ` +
      `cannot represent — RFC 8259 §6 lets an implementation set limits ` +
      `on the range of numbers it accepts, and Vera's accepted range is ` +
      `the finite Float64 values.  Keep the magnitude at or below ` +
      `1.7976931348623157e308, or carry the value as a string.`
    );
  }

  function loneSurrogateMessage(codePoint) {
    const hex = codePoint.toString(16).toUpperCase().padStart(4, "0");
    return (
      `json_parse: \\u${hex} decodes to a lone surrogate, which ` +
      `is not a Unicode scalar value — a Vera string is a sequence of ` +
      `scalar values, so this text has no representable decoding.  Write ` +
      `the character as a matched high-then-low surrogate escape pair, or ` +
      `remove the escape.`
    );
  }

  // Replace every bare NaN / Infinity / -Infinity with ``0``, reporting
  // the first one replaced.  String literals are copied through
  // untouched, so ``{"k":"NaN"}`` — ordinary JSON — is not a candidate.
  //
  // Used ONLY after JSON.parse has already rejected the text, so it
  // cannot widen the accept domain; it only decides which sentence
  // explains the refusal.  Naming the FIRST constant in document order
  // matches the reference host, whose ``parse_constant`` hook is
  // called left to right and records the first it is handed.
  // A token only counts where a VALUE may begin: at the start of the
  // text, or after '[', ',' or ':'.  Whitespace does not move that.
  // Without the constraint the scan found NaN at offset 1 of "-NaN",
  // substituted, re-parsed "-0" successfully and reported the shared
  // sentence — where the reference host, whose parser never reaches the
  // token at all, gives a plain syntax error.  Note '{' is NOT a
  // value-start: what may follow it is a key.
  function stripBareNonFinite(text) {
    let out = "";
    let first = null;
    let i = 0;
    let atValueStart = true;
    while (i < text.length) {
      const c = text[i];
      if (c === '"') {
        const start = i;
        i++;
        while (i < text.length) {
          if (text[i] === "\\") { i += 2; continue; }
          if (text[i] === '"') { i++; break; }
          i++;
        }
        out += text.slice(start, i);
        atValueStart = false;
        continue;
      }
      // RFC 8259 §2 whitespace: space, tab, LF, CR.
      if (c === " " || c === "\t" || c === "\n" || c === "\r") {
        out += c;
        i++;
        continue;
      }
      if (atValueStart) {
        const token = NON_FINITE_TOKENS.find((t) => text.startsWith(t, i));
        if (token !== undefined) {
          if (first === null) first = token;
          out += "0";
          i += token.length;
          atValueStart = false;
          continue;
        }
      }
      atValueStart = (c === "[" || c === "," || c === ":");
      out += c;
      i++;
    }
    return { first, text: out };
  }

  // The first lone surrogate code unit in a JS string, or null.
  //
  // A JS string is UTF-16, so a paired astral character is STORED as
  // two surrogate code units and is perfectly representable — the pair
  // has to be consumed whole before anything is judged lone, or every
  // emoji in every document would be refused.  The reference host's
  // twin needs no pairing step: ``json.loads`` has already combined a
  // well-formed escape pair into one astral code point, so a plain
  // range test is complete there.  Same rule, two representations of
  // the decoded value.
  function firstLoneSurrogateInString(s) {
    for (let i = 0; i < s.length; i++) {
      const unit = s.charCodeAt(i);
      if (unit >= 0xd800 && unit <= 0xdbff) {
        const next = i + 1 < s.length ? s.charCodeAt(i + 1) : 0;
        if (next >= 0xdc00 && next <= 0xdfff) { i++; continue; }
        return unit;
      }
      if (unit >= 0xdc00 && unit <= 0xdfff) return unit;
    }
    return null;
  }

  // One walk over a parseJsonOrdered tree for both value-level
  // exclusions — a string holding a lone surrogate, and a number that
  // is not finite — returning the Err sentence itself, exactly as
  // ``first_domain_violation`` does on the reference host.  Document
  // order means, for an object, each key before its own value; one
  // traversal for both kinds is what makes "whichever comes first names
  // the refusal" the rule rather than a precedence table the two hosts
  // could implement differently.  Keys are checked as well as values: a
  // key crosses the WASM boundary as a string exactly like a value does.
  //
  // ``1e999`` is where the number arm earns its place: syntactically
  // valid RFC 8259 that JSON.parse accepts, decoding to Infinity, which
  // the bare-constant gate above never sees because the text IS valid
  // JSON.  Same exclusion, a different entry route, its own sentence.
  function firstDomainViolation(value) {
    // #1502: a loop over an explicit stack, not a recursion, so no depth
    // ends the walk.  What is still to be checked, last first: a key as
    // ``[true, key]``, a value as ``[false, value]``; document order, so
    // whichever violation comes first names the refusal.
    const pending = [[false, value]];
    while (pending.length > 0) {
      const [isKey, node] = pending.pop();
      if (isKey) {
        const codePoint = firstLoneSurrogateInString(String(node));
        if (codePoint !== null) return loneSurrogateMessage(codePoint);
        continue;
      }
      if (typeof node === "string") {
        const codePoint = firstLoneSurrogateInString(node);
        if (codePoint !== null) return loneSurrogateMessage(codePoint);
      } else if (typeof node === "number") {
        if (Number.isFinite(node)) continue;
        // NaN is unreachable from here — JSON.parse rejects the bare
        // constant before this walk runs, and no numeric literal decodes
        // to one — but it is named rather than folded into the negative
        // branch, because ``node > 0`` is false for NaN and would report
        // "-Infinity".  The reference host's twin gets the name from
        // ``_NON_FINITE_NAMES``, which covers all three; a host that
        // answers differently on a case neither can reach today is a
        // divergence waiting for the day one of them can.
        const name = Number.isNaN(node)
          ? "NaN"
          : (node > 0 ? "Infinity" : "-Infinity");
        return nonFiniteNumberMessage(name);
      } else if (Array.isArray(node)) {
        for (let i = node.length - 1; i >= 0; i--) pending.push([false, node[i]]);
      } else if (node instanceof Map) {
        const entries = [...node];
        for (let i = entries.length - 1; i >= 0; i--) {
          pending.push([false, entries[i][1]]);
          pending.push([true, entries[i][0]]);
        }
      }
    }
    return null;
  }

  if (needed.has("json_parse")) {
    imports.vera.json_parse = (ptr, len) => {
      const text = readString(ptr, len);
      // Same failure-domain split as hostMdParse: only JSON.parse
      // errors become Err(String); gcGuard-walk failures trap loudly.
      try {
        JSON.parse(text);
      } catch (e) {
        // #1306: if the ONLY thing wrong with the text is a bare
        // JavaScript constant, both hosts say so in one sentence.  The
        // stripped text is handed back to JSON.parse rather than
        // trusted: a token that merely looks like one (``Infinity_x``)
        // leaves the document malformed, so it falls through to the
        // host parser's own syntax message, which is what every other
        // malformed input has always reported.
        const probe = stripBareNonFinite(text);
        if (probe.first !== null) {
          let strippedParses = true;
          try { JSON.parse(probe.text); } catch { strippedParses = false; }
          if (strippedParses) {
            return allocResultErrString(nonFiniteParseMessage(probe.first));
          }
        }
        return allocResultErrString(e.message || String(e));
      }
      // #1293: JSON.parse decided whether the text is JSON; its result
      // is discarded because it cannot carry key order.  The tree the
      // ADT is built from comes from the order-preserving re-scan.
      const parsed = parseJsonOrdered(text);
      // The value-level half of the domain, checked on the decoded
      // VALUE and before anything crosses into WASM memory.  A lone
      // surrogate (#1308) has no UTF-8 encoding and no Vera string can
      // hold one: past this point writeJson reaches allocString, whose
      // TextEncoder silently substituted U+FFFD — a different value
      // than the text encoded, with nothing to tell the caller.  A
      // number that overflowed to an infinity (#1306) would reach
      // json_stringify's refusal instead, one call too late and on a
      // value the domain says never gets in.
      const violation = firstDomainViolation(parsed);
      if (violation !== null) {
        return allocResultErrString(violation);
      }
      // #708 (PR #707): root jsonPtr before allocResultOkI32's alloc
      // can fire GC; the roots (a heap block, #1502) are released on
      // the way out.
      return withHostRoots((roots) => {
        const jsonPtr = writeJson(roots, parsed);
        roots.push(jsonPtr);
        return allocResultOkI32(jsonPtr);
      });
    };
  }

  if (needed.has("json_stringify")) {
    imports.vera.json_stringify = (ptr) => {
      // #1293: the canonical form of spec §9.7.1, emitted by a walk
      // that mirrors the reference host's ``dumps_canonical`` — compact
      // separators, insertion-ordered keys, ECMAScript number
      // rendering, and a refusal on a non-finite number rather than the
      // silent ``null`` bare JSON.stringify would substitute.
      // #1676: the read reaches each object's members through the
      // module's map exports, which allocate, so the value stays rooted
      // for the whole read.
      return allocString(stringifyCanonical(gcRooted(ptr, () => readJson(ptr))));
    };
  }

  // ── Http host imports ─────────────────────────────────────────
  // Uses synchronous XMLHttpRequest (browser) with a guard for
  // non-browser runtimes (Node.js) that returns a clear Err.
  if (needed.has("http_get")) {
    imports.vera.http_get = (urlPtr, urlLen) => {
      const url = readString(urlPtr, urlLen);
      try {
        if (typeof XMLHttpRequest === "undefined") {
          return allocResultErrString(
            "Unsupported runtime: synchronous HTTP requires XMLHttpRequest (browser only)");
        }
        const xhr = new XMLHttpRequest();
        xhr.open('GET', url, false);
        xhr.send();
        if (xhr.status >= 200 && xhr.status < 300) {
          return allocResultOkString(xhr.responseText);
        }
        return allocResultErrString(`HTTP ${xhr.status}: ${xhr.statusText}`);
      } catch (e) {
        return allocResultErrString(e.message || 'HTTP request failed');
      }
    };
  }

  if (needed.has("http_post")) {
    imports.vera.http_post = (urlPtr, urlLen, bodyPtr, bodyLen) => {
      const url = readString(urlPtr, urlLen);
      const body = readString(bodyPtr, bodyLen);
      try {
        if (typeof XMLHttpRequest === "undefined") {
          return allocResultErrString(
            "Unsupported runtime: synchronous HTTP requires XMLHttpRequest (browser only)");
        }
        const xhr = new XMLHttpRequest();
        xhr.open('POST', url, false);
        xhr.setRequestHeader('Content-Type', 'application/json');
        xhr.send(body);
        if (xhr.status >= 200 && xhr.status < 300) {
          return allocResultOkString(xhr.responseText);
        }
        return allocResultErrString(`HTTP ${xhr.status}: ${xhr.statusText}`);
      } catch (e) {
        return allocResultErrString(e.message || 'HTTP request failed');
      }
    };
  }

  // ── Fused-async host imports (#841) ────────────────────────────
  // The browser runtime stays EAGER (spec-conformant: §9.5.4 says an
  // implementation MAY evaluate concurrently; value semantics are
  // identical either way).  The request fires synchronously at the
  // async(...) point — preserving program order for request issuance,
  // exactly like the eager identity lowering — but only the raw
  // (isOk, payload) strings are buffered JS-side; the Result ADT is
  // built at await time on demand.  Buffering the strings rather than
  // an eagerly-built ADT pointer matters for GC: a guest heap pointer
  // held only in a JS map is invisible to the conservative scan and
  // would be swept (#570/#692 class); JS strings live host-side.
  const futureStore = new Map();
  let nextFutureHandle = 1;

  const syncFetch = (method, url, body) => {
    try {
      if (typeof XMLHttpRequest === "undefined") {
        return [false,
          "Unsupported runtime: synchronous HTTP requires XMLHttpRequest (browser only)"];
      }
      const xhr = new XMLHttpRequest();
      xhr.open(method, url, false);
      if (method === 'POST') {
        xhr.setRequestHeader('Content-Type', 'application/json');
        xhr.send(body);
      } else {
        xhr.send();
      }
      if (xhr.status >= 200 && xhr.status < 300) {
        return [true, xhr.responseText];
      }
      return [false, `HTTP ${xhr.status}: ${xhr.statusText}`];
    } catch (e) {
      return [false, e.message || 'HTTP request failed'];
    }
  };

  if (needed.has("async_http_get")) {
    imports.vera.async_http_get = (urlPtr, urlLen) => {
      const url = readString(urlPtr, urlLen);
      const handle = nextFutureHandle++;
      futureStore.set(handle, syncFetch('GET', url));
      return handle;
    };
  }

  if (needed.has("async_http_post")) {
    imports.vera.async_http_post = (urlPtr, urlLen, bodyPtr, bodyLen) => {
      const url = readString(urlPtr, urlLen);
      const body = readString(bodyPtr, bodyLen);
      const handle = nextFutureHandle++;
      futureStore.set(handle, syncFetch('POST', url, body));
      return handle;
    };
  }

  if (needed.has("async_await")) {
    imports.vera.async_await = (handle) => {
      const outcome = futureStore.get(handle);
      if (outcome === undefined) {
        // Mirrors the native defensive branch: a live wrapper implies
        // a live store entry; surface a value-level Err, not a crash.
        return allocResultErrString(
          "await: future was already reclaimed (#841 invariant violation — please report)");
      }
      const [isOk, payload] = outcome;
      return isOk ? allocResultOkString(payload)
                  : allocResultErrString(payload);
    };
  }

  // ── Inference host imports ─────────────────────────────────────
  // LLM API keys cannot safely be embedded in client-side JavaScript —
  // they would be visible in page source and network requests.  Return
  // a rich Err explaining the constraint and the recommended pattern.

  if (needed.has("inference_complete")) {
    imports.vera.inference_complete = (promptPtr, promptLen) => {
      return allocResultErrString(
        "The Inference effect cannot run in the browser directly. " +
        "LLM API keys embedded in client-side JavaScript are visible in " +
        "page source and network requests, creating a serious security risk. " +
        "To use Inference in a browser application, implement a server-side " +
        "proxy endpoint that holds the API key and forwards completion " +
        "requests from your frontend. Call that endpoint with the Http effect instead."
      );
    };
  }

  // ── DB host imports (#229) ─────────────────────────────────────
  // SQL execution needs a database driver and credentials that cannot
  // live safely in client-side JavaScript.  Both ops return a
  // Result<_, String>, so a deliberate Err is a valid value on either op: a
  // Result is tag-dispatched (tag 1 = Err, str_ptr @+4, str_len @+8), so a
  // fully-formed Err never touches the Ok payload — whose size differs by op
  // (db_query's grid Ok is 12 bytes, db_execute's Int Ok is 16).  Mirrors the
  // Inference stub above.

  if (needed.has("db_query")) {
    imports.vera.db_query = (sqlPtr, sqlLen, paramsPtr, paramsCount) => {
      return allocResultErrString(
        "The DB effect cannot run in the browser directly. " +
        "Database access requires a driver and credentials that would be " +
        "exposed in client-side JavaScript. To use DB in a browser application, " +
        "run the query on a server-side endpoint and call it with the Http effect instead."
      );
    };
  }

  if (needed.has("db_execute")) {
    imports.vera.db_execute = (sqlPtr, sqlLen, paramsPtr, paramsCount) => {
      return allocResultErrString(
        "The DB effect cannot run in the browser directly. " +
        "Database access requires a driver and credentials that would be " +
        "exposed in client-side JavaScript. To use DB in a browser application, " +
        "run the statement on a server-side endpoint and call it with the Http effect instead."
      );
    };
  }

  // ── Random host imports (#465) ─────────────────────────────────
  // All three back onto Math.random() — fast, non-cryptographic,
  // adequate for games and simulations.  No determinism / seeding
  // is offered yet (would require a separate `Random.seed` op
  // tracked as future work in #465).

  if (needed.has("random_int")) {
    // random_int(low: i64, high: i64) -> i64.  Inclusive range.
    // Math.random() returns [0, 1); scale to (high - low + 1)
    // values then offset by low.  BigInt arithmetic keeps i64
    // semantics on the WASM boundary.
    imports.vera.random_int = (lowBig, highBig) => {
      // Guard: i64 can hold values outside JS's 53-bit safe integer
      // range.  Silently coercing a BigInt like 2^60 to Number loses
      // precision and the returned span/result can be off by
      // thousands.  Throw a clear error instead so callers see a
      // real failure instead of subtle wrong numbers.  The WASM
      // runtime turns this into a trap the host can surface.
      const MIN_SAFE = BigInt(Number.MIN_SAFE_INTEGER);
      const MAX_SAFE = BigInt(Number.MAX_SAFE_INTEGER);
      if (lowBig < MIN_SAFE || highBig > MAX_SAFE) {
        throw new Error(
          `random_int bounds exceed JavaScript safe integer range ` +
          `[${Number.MIN_SAFE_INTEGER}, ${Number.MAX_SAFE_INTEGER}]; ` +
          `got [${lowBig}, ${highBig}]. ` +
          `Use smaller bounds or adjust the runtime to use BigInt arithmetic.`
        );
      }
      if (highBig < lowBig) {
        throw new Error(
          `random_int requires low <= high; got low=${lowBig}, high=${highBig}.`
        );
      }
      const low = Number(lowBig);
      const high = Number(highBig);
      const span = high - low + 1;
      const r = Math.floor(Math.random() * span);
      return BigInt(low + r);
    };
  }
  if (needed.has("random_float")) {
    // random_float() -> f64 in [0.0, 1.0)
    imports.vera.random_float = () => Math.random();
  }
  if (needed.has("random_bool")) {
    // random_bool() -> i32 (0 or 1)
    imports.vera.random_bool = () => (Math.random() < 0.5 ? 1 : 0);
  }

  // ── Math host imports (#467) ───────────────────────────────────
  // Log/trig families — all Float64 → Float64 except atan2 which
  // is (y, x) → angle.  Constants pi/e and sign/clamp/float_clamp
  // are inlined in WAT by the compiler, so they don't appear here.
  // `Math.log`, `Math.log2`, `Math.log10` and the trig functions
  // follow IEEE 754: NaN for out-of-domain inputs, ±Infinity for
  // overflow.  Matches the Python runtime's `math.*` semantics.
  const _mathUnary = {
    log:   Math.log,
    log2:  Math.log2,
    log10: Math.log10,
    sin:   Math.sin,
    cos:   Math.cos,
    tan:   Math.tan,
    asin:  Math.asin,
    acos:  Math.acos,
    atan:  Math.atan,
  };
  for (const [name, fn] of Object.entries(_mathUnary)) {
    if (needed.has(name)) {
      imports.vera[name] = fn;
    }
  }
  if (needed.has("atan2")) {
    // Note argument order: (y, x), matching POSIX / Math.atan2.
    imports.vera.atan2 = Math.atan2;
  }

  // ── Html host imports ──────────────────────────────────────────
  // Lenient HTML parser using DOMParser (browser) or returning Err
  // in non-browser runtimes (Node.js).

  // Write a JS HTML node object to WASM memory as HtmlNode ADT.
  // HtmlElement: tag=0, String(name)+4, Map handle+12, Array(ptr,len)+16, total=24
  // HtmlText: tag=1, String(content)+4, total=16
  // HtmlComment: tag=2, String(content)+4, total=16
  // #1502: the twin of ``write_html`` (vera/wasm/html_serde.py): a loop
  // over an explicit stack of the open elements, not a recursion, its
  // roots in ``roots`` (a ``HostRoots``, a heap block), each node's
  // released once it is written, so no depth or width of tree ends it.
  // It allocates in the order the recursive walk did.  The returned
  // pointer is NOT rooted.
  function writeHtml(roots, node) {
    const frames = [];
    let current = node;
    for (;;) {
      let ptr = -1;
      if (current.tag === 'comment' || current.tag === 'text') {
        // HtmlComment tag=2 / HtmlText tag=1, String(content)+4, total=16.
        // #708: root the body's ptr before allocString fires GC.
        const mark = roots.mark();
        ptr = roots.push(alloc(16));
        writeI32(ptr, current.tag === 'comment' ? 2 : 1);
        const [sp, sl] = allocString(current.content || '');
        writeI32(ptr + 4, sp);
        writeI32(ptr + 8, sl);
        roots.release(mark);
      } else {
        // element: #708, root each intermediate before any alloc that
        // could fire GC.
        const mark = roots.mark();
        const [np, nl] = allocString(current.name || '');
        roots.push(np);
        // Attributes as Map<String, String>, built by the module's own
        // map functions (#1676).
        const wrapperPtr = roots.push(
          allocMapOf(current.attrs ? Object.entries(current.attrs) : [], 's'));
        const children = current.children || [];
        const arrPtr = children.length > 0 ? roots.push(alloc(children.length * 4)) : 0;
        frames.push({ children, i: 0, np, nl, wrapperPtr, arrPtr, mark });
      }
      // Store each finished node in its parent's rooted children array,
      // close each element whose last child it was, and find the next.
      for (;;) {
        if (ptr >= 0) {
          if (frames.length === 0) return ptr;
          const top = frames[frames.length - 1];
          writeI32(top.arrPtr + top.i * 4, ptr);
          top.i += 1;
        }
        const top = frames[frames.length - 1];
        if (top.i < top.children.length) {
          current = top.children[top.i];
          break;
        }
        frames.pop();
        ptr = alloc(24);
        writeI32(ptr, 0);
        writeI32(ptr + 4, top.np);
        writeI32(ptr + 8, top.nl);
        writeI32(ptr + 12, top.wrapperPtr);
        writeI32(ptr + 16, top.arrPtr);
        writeI32(ptr + 20, top.children.length);
        roots.release(top.mark);
      }
    }
  }

  // Read an HtmlNode ADT from WASM memory to a JS object, which keeps its
  // own heap pointer as ``ptr`` so a query can answer with the nodes the
  // tree already holds (#1502).  A loop over an explicit stack, in
  // document order, not a recursion.
  function readHtml(ptr) {
    const holder = [null];
    const pending = [[ptr, holder, 0]];
    while (pending.length > 0) {
      const [nodePtr, container, place] = pending.pop();
      container[place] = readHtmlNode(nodePtr, pending);
    }
    return holder[0];
  }
  function readHtmlNode(ptr, pending) {
    const tag = readI32(ptr);
    if (tag === 1) {
      const sp = readI32(ptr + 4);
      const sl = readI32(ptr + 8);
      return { tag: 'text', content: readString(sp, sl), ptr };
    }
    if (tag === 2) {
      const sp = readI32(ptr + 4);
      const sl = readI32(ptr + 8);
      return { tag: 'comment', content: readString(sp, sl), ptr };
    }
    // tag === 0: element
    const np = readI32(ptr + 4);
    const nl = readI32(ptr + 8);
    const name = readString(np, nl);
    // #1676: the i32 at +12 is the module's own attributes
    // Map<String, String>, read in its order.
    const wrapperPtr = readI32(ptr + 12);
    const arrPtr = readI32(ptr + 16);
    const arrLen = readI32(ptr + 20);
    const attrs = {};
    for (const [k, v] of mapEntries(wrapperPtr, 's')) {
      attrs[k] = v;
    }
    const children = new Array(arrLen).fill(null);
    for (let i = arrLen - 1; i >= 0; i--) {
      pending.push([readI32(arrPtr + i * 4), children, i]);
    }
    return { tag: 'element', name, attrs, children, ptr };
  }

  // Convert DOM node tree to HtmlNode JS object
  function domToHtml(domNode) {
    // #1502: a loop over an explicit stack, not a recursion.
    const holder = [null];
    const pending = [[domNode, holder, 0]];
    while (pending.length > 0) {
      const [dom, container, place] = pending.pop();
      let node;
      if (dom.nodeType === 8) {
        node = { tag: 'comment', content: dom.textContent || '' };
      } else if (dom.nodeType === 1) {
        const attrs = {};
        for (const attr of dom.attributes) {
          attrs[attr.name] = attr.value;
        }
        const kids = [...dom.childNodes];
        const children = new Array(kids.length).fill(null);
        for (let i = kids.length - 1; i >= 0; i--) pending.push([kids[i], children, i]);
        node = { tag: 'element', name: dom.tagName.toLowerCase(), attrs, children };
      } else {
        // A text node, and other node types as text.
        node = { tag: 'text', content: dom.textContent || '' };
      }
      container[place] = node;
    }
    return holder[0];
  }

  // Simple HTML to string serializer
  function escapeHtml(s) {
    return s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;');
  }
  function escapeAttr(s) {
    return s.replace(/&/g, '&amp;').replace(/</g, '&lt;').replace(/>/g, '&gt;').replace(/"/g, '&quot;');
  }

  // #1502: htmlToString, htmlText and htmlQuery are loops over an explicit
  // stack, not recursions, mirroring their twins in vera/runtime/html.py.
  const HTML_VOID_ELEMENTS = new Set(['area','base','br','col','embed','hr','img','input','link','meta','param','source','track','wbr']);
  function htmlToString(node) {
    const parts = [];
    // A node to write, or an element's end tag as its text.
    const pending = [node];
    while (pending.length > 0) {
      const item = pending.pop();
      if (typeof item === 'string') { parts.push(item); continue; }
      if (item.tag === 'text') { parts.push(escapeHtml(item.content || '')); continue; }
      if (item.tag === 'comment') {
        const c = (item.content || '').replace(/-->/g, '-- >');
        parts.push(`<!--${c}-->`);
        continue;
      }
      const name = item.name || 'div';
      let attrStr = '';
      if (item.attrs) {
        for (const [k, v] of Object.entries(item.attrs)) {
          attrStr += ` ${k}="${escapeAttr(v)}"`;
        }
      }
      parts.push(`<${name}${attrStr}>`);
      if (HTML_VOID_ELEMENTS.has(name.toLowerCase())) continue;
      pending.push(`</${name}>`);
      const children = item.children || [];
      for (let i = children.length - 1; i >= 0; i--) pending.push(children[i]);
    }
    return parts.join('');
  }

  // Extract text content, in document order
  function htmlText(node) {
    const parts = [];
    const pending = [node];
    while (pending.length > 0) {
      const item = pending.pop();
      if (item.tag === 'text') parts.push(item.content || '');
      else if (item.tag !== 'comment') {
        const children = item.children || [];
        for (let i = children.length - 1; i >= 0; i--) pending.push(children[i]);
      }
    }
    return parts.join('');
  }

  // Simple CSS selector matcher
  function htmlMatchesSelector(node, sel) {
    if (node.tag !== 'element') return false;
    if (sel.startsWith('#')) return (node.attrs || {}).id === sel.slice(1);
    if (sel.startsWith('.')) return ((node.attrs || {}).class || '').split(/\s+/).includes(sel.slice(1));
    if (sel.startsWith('[') && sel.endsWith(']')) return sel.slice(1, -1) in (node.attrs || {});
    return node.name === sel;
  }

  // CSS selector query (descendant combinator)
  function htmlQuery(node, selector) {
    const parts = selector.trim().split(/\s+/);
    if (!parts.length) return [];
    const results = [];
    // A visit of an element at selector part ``depth`` that matches either
    // takes it (at the last part) or visits its children at the next part;
    // then it visits its children from the first part.  Pushed last first,
    // so the visits run in the order the recursive walk made them.
    const pending = [[node, 0]];
    while (pending.length > 0) {
      const [n, depth] = pending.pop();
      if (n.tag !== 'element') continue;
      const children = n.children || [];
      for (let i = children.length - 1; i >= 0; i--) pending.push([children[i], 0]);
      if (htmlMatchesSelector(n, parts[depth])) {
        if (depth === parts.length - 1) {
          results.push(n);
        } else {
          for (let i = children.length - 1; i >= 0; i--) pending.push([children[i], depth + 1]);
        }
      }
    }
    return results;
  }

  if (needed.has("html_parse")) {
    imports.vera.html_parse = (ptr, len) => {
      const text = readString(ptr, len);
      // Same failure-domain split as hostMdParse: only parsing
      // (DOMParser + domToHtml) failures become Err(String); a
      // failure in the gcGuard walk below traps loudly.
      let root;
      try {
        if (typeof DOMParser !== "undefined") {
          const parser = new DOMParser();
          const doc = parser.parseFromString(text, 'text/html');
          root = domToHtml(doc.body);
        } else {
          // Node.js fallback: simple regex-based parser for basic HTML
          // Just wrap content as a single text node
          return allocResultErrString(
            "Unsupported runtime: HTML parsing requires DOMParser (browser only)");
        }
      } catch (e) {
        return allocResultErrString(String(e.message || 'HTML parse error'));
      }
      // #708 (PR #707): same gcGuard discipline as
      // json_parse — root nodePtr before allocResultOkI32 fires
      // GC.
      return withHostRoots((roots) => {
        const nodePtr = writeHtml(roots, root);
        roots.push(nodePtr);
        return allocResultOkI32(nodePtr);
      });
    };
  }

  if (needed.has("html_to_string")) {
    imports.vera.html_to_string = (ptr) => {
      // #1676: rooted for the whole read, since the map exports allocate.
      const node = gcRooted(ptr, () => readHtml(ptr));
      const text = htmlToString(node);
      return allocString(text);
    };
  }

  if (needed.has("html_query")) {
    imports.vera.html_query = (nodePtr, selPtr, selLen) => {
      const selector = readString(selPtr, selLen);
      // The input tree stays rooted across the read, whose map reads
      // allocate, and across the result array's alloc: the matches are
      // the tree's own nodes (#1502), immutable values a result may share,
      // so nothing is written back and no match needs a root of its own.
      return gcRooted(nodePtr, () => {
        const matches = htmlQuery(readHtml(nodePtr), selector);
        const count = matches.length;
        let arrPtr = 0;
        if (count > 0) {
          arrPtr = alloc(count * 4);
          for (let i = 0; i < count; i++) writeI32(arrPtr + i * 4, matches[i].ptr);
        }
        return [arrPtr, count];
      });
    };
  }

  if (needed.has("html_text")) {
    imports.vera.html_text = (ptr) => {
      // #1676: rooted for the whole read, since the map exports allocate.
      const node = gcRooted(ptr, () => readHtml(ptr));
      return allocString(htmlText(node));
    };
  }

  // #735: every import the module declares is a row of the built-in
  // registry, and is bound.
  for (const name of needed) {
    const row = hostImportRow(name);
    if (row === undefined) {
      throw new Error(
        `the module imports vera.${name}, which no row of the built-in registry`
        + ' declares (HOST_IMPORTS in vera/builtins.py)');
    }
    if (typeof imports.vera[name] !== 'function') {
      throw new Error(
        `the browser runtime binds no vera.${name}, an import of the registry's`
        + ` ${row.family} row ${row.name}`);
    }
    if (FAILURE_VALUED.has(name)) {
      imports.vera[name] = failureValued(name, FAILURE_VALUED.get(name), imports.vera[name]);
    }
  }

  return imports;
}

// ---------------------------------------------------------------------------
// Public API
// ---------------------------------------------------------------------------

/**
 * Initialize the Vera runtime from a URL (browser) or fetch Response.
 * Idempotent — calling init() twice is a no-op.
 *
 * @param {string|URL|Response} [wasmSource] URL to .wasm file, or a Response.
 *   Defaults to './module.wasm' relative to this module.
 * @param {object} [options]
 * @param {string[]} [options.stdin] Pre-queued input lines for IO.read_line.
 * @param {string[]} [options.args] Command-line arguments for IO.args.
 * @param {Object<string,string>} [options.env] Environment variables for IO.get_env.
 */
export async function init(wasmSource, options = {}) {
  if (wasm) return;

  // Apply options
  if (options.stdin) stdinQueue = [...options.stdin];
  if (options.args) cliArgs = [...options.args];
  if (options.env) envVars = { ...options.env };

  let module;
  let moduleBytes; // #920: raw bytes, for state-import type reflection
  if (wasmSource instanceof ArrayBuffer || ArrayBuffer.isView(wasmSource)) {
    // Node.js path: raw bytes
    moduleBytes = ArrayBuffer.isView(wasmSource)
      ? new Uint8Array(wasmSource.buffer, wasmSource.byteOffset, wasmSource.byteLength)
      : new Uint8Array(wasmSource);
    module = await WebAssembly.compile(wasmSource);
  } else {
    // Browser path: URL or Response
    const url = wasmSource ?? new URL('./module.wasm', import.meta.url);
    const response = url instanceof Response ? url : await fetch(url);
    const bytes = await response.arrayBuffer();
    moduleBytes = new Uint8Array(bytes);
    module = await WebAssembly.compile(bytes);
  }

  const importObject = buildImportObject(module, moduleBytes);
  const instance = await WebAssembly.instantiate(module, importObject);
  wasm = instance.exports;
}

/**
 * Initialize the Vera runtime from raw WASM bytes (Node.js convenience).
 * @param {ArrayBuffer|Uint8Array|Buffer} bytes
 * @param {object} [options] Same options as init().
 */
export async function initFromBytes(bytes, options = {}) {
  return init(bytes, options);
}

/**
 * Call an exported WASM function by name.
 * @param {string} fnName
 * @param {...(number|bigint)} args
 * @returns {number|bigint|undefined}
 */
export function call(fnName, ...args) {
  if (!wasm) throw new Error('Runtime not initialized — call init() first');
  const fn = wasm[fnName];
  if (typeof fn !== 'function') {
    throw new Error(`No exported function '${fnName}'`);
  }
  exitCode = null;
  lastViolation = '';
  lastTrap = null;
  try {
    return fn(...args);
  } catch (e) {
    if (e instanceof VeraExit) {
      exitCode = e.code;
      return undefined;
    }
    // #1479: everything leaves here named — kind, message and Fix.
    throw classifyTrap(e);
  }
}

/** Return all captured IO.print output. */
export function getStdout() {
  return stdoutBuf;
}

/** Clear captured IO.print output. */
export function clearStdout() {
  stdoutBuf = '';
}

/** Return captured IO.stderr output (#463). */
export function getStderr() {
  return stderrBuf;
}

/** Clear captured IO.stderr output. */
export function clearStderr() {
  stderrBuf = '';
}

/** Return current State<T> top-of-stack values. */
export function getState() {
  const result = {};
  for (const [k, v] of Object.entries(stateCells)) {
    const top = v[v.length - 1];
    result[k] = typeof top === 'bigint' ? Number(top) : top;
  }
  return result;
}

/** Reset all State<T> stacks to a single default cell. */
export function resetState() {
  for (const key of Object.keys(stateCells)) {
    stateCells[key] = [stateDefaultFor(key)];
  }
}

/** Return the exit code from IO.exit, or null if not called. */
export function getExitCode() {
  return exitCode;
}

/** Reset all runtime state for a fresh execution. */
export function reset() {
  stdoutBuf = '';
  stderrBuf = '';
  lastViolation = '';
  lastTrap = null;
  exitCode = null;
  resetState();
  stdinQueue = [];
}

/** Return the program's exported function names: the runtime's own
 *  (`vera.alloc`, `vera.register_wrapper`) are left out by their prefix,
 *  so a program's public `alloc` is listed (#1694). */
export function getExports() {
  if (!wasm) return [];
  return Object.entries(wasm)
    .filter(([_, v]) => typeof v === 'function')
    .map(([k]) => k)
    .filter(k => !k.startsWith(RUNTIME_EXPORT_PREFIX));
}

export { VeraExit, VeraTrap };
export default init;
