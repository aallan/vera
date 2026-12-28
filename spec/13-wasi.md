# Chapter 13: WASI Preview 2 Target

## 13.1 Overview

The `wasi-p2` compilation target packages a Vera program as a
**WebAssembly component** whose host imports are implemented on top of
WASI 0.2 interfaces.  The artefact runs under any stock wasip2 host
(`wasmtime run`, wasmtime-py's `component.Linker.add_wasip2()`) with no
Vera-specific host bindings.

A program with an effect handler (`handle[Exn<E>]` or `handle[State<T>]`,
Section 7.7.2)
compiles to WebAssembly's exception-handling instructions, in both
worlds.  The `wasmtime` command leaves them off by default (measured on
46.0.1) and refuses the component at load with `exceptions proposal not
enabled`.  Turn them on with `wasmtime run -W exceptions=y` or
`wasmtime serve -W exceptions=y`.  `vera run --target wasi-p2` turns them
on itself.

```bash
vera compile --target wasi-p2 program.vera   # write a binary component
vera compile --target wasi-p2 --wat program.vera  # print component text
vera run --target wasi-p2 program.vera       # execute under the built-in wasip2 host
```

**Status: Partially implemented.**  The target covers the **IO and Random host
families** (Section 13.4).  It is not a blanket "WASI 0.2 compliant"
mode: a program using any other host family (Http, Inference, DB, Async) is rejected with a diagnostic
naming the unsupported family, never silently compiled against the core
target instead.  A `State<T>` cell is a global of the module (Section 12.4.2)
and needs no host, so a program with `State` runs in both worlds.  `Map` and `Set` are the module's own code (Section 9.4.3)
and run in both worlds at every instance, and so are `json_parse` and
`json_stringify` (Section 9.7.1), the regular expressions (Section 9.6.20), the
`Decimal` functions (Section 9.7.2), the five Markdown functions (Section 9.7.3), the logarithms and trigonometric functions
(Section 9.6.10) and the five HTML functions (Section 9.7.4).

The core `wasm` target (Chapters 11–12) is the default and the
canonical compilation model; the browser runtime (Section 12.9) is
unaffected.  The `wasi-p2` component embeds the **unchanged core
module** (post-processed only at the WAT level, as described below),
so all Chapter 11 semantics (contract insertion, GC, traps) are
inherited, not reimplemented.

## 13.2 Component Architecture

The emitter (`vera/codegen/wasi.py`) produces a single component
wrapping two core modules:

![The emitted component: core module $Main calls every vera.* op through a funcref dispatch table that core module $Adapter fills at instantiation, implementing the ops over canon-lowered WASI imports; the component exports wasi:cli/run.](../assets/diagrams/wasi-component.svg)

<details>
<summary>Text version</summary>

```text
component
├── core module $Main      — the ordinary Vera core module, with:
│     · each (import "vera" "op") replaced by a same-named
│       call_indirect shim through $Main's one function table,
│       which it exports
│     · a GC-exempt scratch arena + cabi_realloc (Section 13.3)
│     · a __wasi_run entry wrapper
├── canon-lowered WASI imports (against $Main's memory + realloc)
├── core module $Adapter   — implements every vera.* op with its
│     exact core signature over the lowered WASI functions, and
│     plants itself into that table via active elem
│     segments at instantiation time
└── exports: wasi:cli/run@0.2.0 (+ a plain lifted `main` when the
    return type is scalar — Section 13.5)
```

</details>

Instantiation order `$Main` → lowers → `$Adapter` is a strict DAG (the
component model forbids instantiation cycles); the table entries of the
ops are written by `$Adapter`'s elem segments strictly before any lifted
export can run, so the shims never call through an unfilled entry.

`$Main` defines one function table, and `$Adapter` defines none.  The
program's lifted closures come first in it, at the indices the core
module gives them (Section 11.10.2), and the host ops follow.  An index
stored in a closure is therefore the same in the component as in the core
module.

Only the WASI interfaces an op-dependency closure needs are
imported: a print-only program imports exactly
`wasi:io/error`, `wasi:io/streams`, and `wasi:cli/stdout`.

## 13.3 The GC-Exempt Arena

Canonical-ABI lowering requires a `cabi_realloc` the host can call to
place lists and strings into guest memory.  Routing those allocations
through the Vera GC heap would be unsound: a collection between two
host writes inside one lowered call could move or sweep the
half-written block (the same use-after-free class as #593/#695, on the
host side).

Instead, `$Main` reserves a fixed 64 KiB scratch arena in linear
memory **below `gc_heap_start`**, so the mark-sweep collector never
scans or sweeps it:

- `cabi_realloc` is a bump allocator over the arena, reset at every
  op entry;
- a 128-byte slab at the arena base holds the fixed-size canonical-ABI
  return areas (retptrs);
- data crossing back into Vera (an `IO.read_bytes`
  payload, the `IO.args` array) is copied out into ordinary GC-heap blocks with
  explicit shadow-stack rooting through the module's own push (the
  `vera.gc_push` export, §12.5.4), mirroring the host runtime's
  `_ShadowGuard` discipline; a block of several cells is sized through
  the module's `vera.alloc_n` export (§12.2.3, §12.5.2).

Host data larger than the arena (for example an argv list over
64 KiB) traps cleanly rather than overflowing into the GC heap.

![The GC-exempt arena: a fixed 64 KiB scratch region below gc_heap_start with a 128-byte retptr slab and a bump cabi_realloc reset at every op entry; data crossing into Vera is copied out to GC-heap blocks with shadow-stack rooting, and oversized host data traps cleanly.](../assets/diagrams/wasi-arena.svg)

## 13.4 Supported Host Surface

| Vera operation | WASI 0.2 backing |
|---|---|
| `IO.print` / `IO.stderr` | `wasi:cli/stdout`, `wasi:cli/stderr` + `wasi:io/streams` (the string's bytes as they are, chunked at the 4096-byte `blocking-write-and-flush` cap) |
| `IO.read_stdin_byte` / `IO.read_key_byte` | `wasi:cli/stdin` + `wasi:io/streams` (one `blocking-read` of one byte per call; the module defines `IO.read_line` and `IO.read_char` over them: Chapter 9, Section 9.5.1) |
| `IO.read_file` / `IO.write_file` / `IO.read_bytes` / `IO.write_bytes` | `wasi:filesystem/types` + `wasi:filesystem/preopens` (paths resolve against the first preopened directory; the adapter implements `IO.read_bytes` and `IO.write_bytes`, which move the bytes as they are, and the module defines `IO.read_file` and `IO.write_file` over them: Chapter 9, Section 9.5.1) |
| `IO.args` | `wasi:cli/environment.get-arguments` (skips `argv[0]`) |
| `IO.get_env` | `wasi:cli/environment.get-environment` |
| `IO.exit` | `wasi:cli/exit` (Section 13.6) |
| `IO.sleep` | `wasi:clocks/monotonic-clock` + `wasi:io/poll.subscribe-duration` |
| `IO.time` | `wasi:clocks/wall-clock.now` |
| `Random.random_bits` | `wasi:random/random.get-random-u64` (the module defines `Random.random_int`, `random_float` and `random_bool` over it: Chapter 12, Section 12.4.5) |

The runtime trap channels (`contract_fail`, `trap`; Section 11.8.5)
are also implemented by the adapter: a contract-violation message, or a
named check's own message, is written to WASI stderr before the trap
fires, after a one-byte mark (a newline, as a write of its own) that
says where the message starts, and a named check traps inside an adapter
function named for its kind, so every kind keeps its classification
(Section 13.6).  The host takes the message from the last such mark that
another write follows: every chunk of a message but its last is a full
4096 bytes, the most one write carries, so the message arrives whole
however long it is, and what the program itself wrote to stderr stays
the program's.  Under another host the mark shows only as the message
starting on a line of its own.

The key a `Map` or `Set` hashes its `String` keys under (Section 9.4.3)
comes from the same place: two words of
`wasi:random/random.get-random-u64`, drawn on the module's first `String`
hash.  A component whose module hashes a `String` key imports
`wasi:random`, which stock `wasmtime run` and `wasmtime serve` provide, and
each instantiation draws a key of its own.

## 13.5 Entry Points

Every component exports `wasi:cli/run@0.2.0`, the world entry stock
`wasmtime run` invokes, whose `run` drives the program's `main`.

When `main` returns a scalar (`Int`/`Nat` as `s64`, `Float64` as
`float64`, or `Unit`), the component additionally exports a plain
lifted `main` returning that value; `vera run --target wasi-p2` calls
it and reports the value exactly as the core target does.  A `main`
returning `String` or a heap value (arrays, ADTs) has no scalar lift
(the pointer would be meaningless outside the instance), so execution
falls back to `wasi:cli/run` and no value is reported.

The target requires a public zero-argument `main`; `vera run --fn`
selects other exports on the core target only.

## 13.6 Divergences from the Core Target

These are inherent to WASI 0.2, not implementation gaps, and each is
pinned by tests:

- **Exit codes degrade to 0/1.**  `wasi:cli/exit@0.2.0` carries only
  ok/err, so `IO.exit(3)` surfaces as exit status 1 under *any* stock
  wasip2 host, including `vera run --target wasi-p2`.
- **The host ends the program at `IO.exit`.**  `wasi:cli/exit` does
  not return, so the host stops the component inside the call and the
  module's own `unreachable` after it (Chapter 11, Section 11.8.5) is
  not reached.  A wasip2 host's stop is a trap to the component, so no
  exception clause intercepts it.
- **No structured trap frames.**  A trap's backtrace does not cross
  the component boundary as data (check 5 in `WASI.md`).  The
  trap *kind* and message are preserved (contract violations
  classify as `contract_violation` with the full violation text, and
  every check `vera.trap` names as its own kind with its own message,
  read from the innermost frame's whole name in the adapter module and
  never from a program function's), but the `frames` list in the JSON
  trap envelope is empty.
- **Environment is a launch-time snapshot.**  The component receives
  its environment once via `get-environment`; the core target reads
  `os.environ` live.  Observable only if the host environment mutates
  mid-run.
- **String-returning `main` reports no value** (Section 13.5).
- **`IO.read_key_byte` reads no key.**  The component reads stdin as a
  stream, a terminal included, so `IO.read_key_byte` is
  `IO.read_stdin_byte` here: wasi:cli 0.2 has no terminal-mode interface
  to enter cbreak with.  `IO.read_char` on a terminal therefore waits for
  Enter, as a cooked read does.  What it returns for given bytes is the
  same on every host: the line and the character are decided in the
  module (Chapter 9, Section 9.5.1).
- **A Windows console line keeps its `\r`.**  On Windows a console
  delivers a typed line as `text\r\n`; `IO.read_line` ends the line at
  the `\n` and keeps the `\r`, as it does for a CRLF in a pipe or a
  file on every platform, so a console line reads as `Ok("text\r")`.
  The reference runtime reads a Windows console line one byte a read
  through CPython's console reader, the raw reader beneath `sys.stdin`
  (`io._WindowsConsoleIO`), and never through the console's descriptor,
  which gives the console code page's bytes (a typed `é` is `0x82` under
  code page 437, which is not UTF-8).  The reader reads the console's
  wide characters and gives their UTF-8 bytes, a character's later bytes
  held by the reader across one-byte reads; the console edits and echoes
  the line as it does for `input()`, and Ctrl-Z ends the input as the
  reader reads it.  The reader does not give a character outside the
  Basic Multilingual Plane whole (CPython's bpo-38325, which CPython's
  own console tests skip), so such a character typed at a console does
  not read as itself, through the reader or through `input()`.  A console CPython reads through its descriptor instead
  (`PYTHONLEGACYWINDOWSSTDIO` set) is read as a stream, in the code
  page's bytes.  The reference runtime reads a Windows console key with
  `msvcrt.getwch()` and holds the key's other UTF-8 bytes for the next
  `IO.read_key_byte` calls, one key at most: the only standard input a
  host holds (Chapter 12, Section 12.4.1.11).

## 13.7 The Server World (`--world server`)

`vera compile --target wasi-p2 --world server` packages an
`<HttpServer>` program (Section 9.5.6) as a component exporting
`wasi:http/incoming-handler@0.2.0#handle`, so the same handler contract
`vera serve` drives natively runs under stock `wasmtime serve`
unmodified:

```bash
vera compile --target wasi-p2 --world server examples/http_server.vera
wasmtime serve examples/http_server.wasm
```

The program must export a public `handle(@Request -> @Response)` (the
Section 9.5.6 validation rules).  A generated adapter wrapper reads
the incoming request's method, path-with-query, headers, and body
through the wasi:http interfaces and copies them into the guest heap.
It then makes the three calls Section 9.5.6 describes, `vera_request`,
`handle` and `vera_response`, and drives the outgoing-response resource
sequence.  Guest traps map to a 500 from
the host.

![The server world: stock wasmtime serve delivers each request through wasi:http; the generated adapter copies what the host read into the guest heap, calls the library's vera_request, the verified handle and the library's vera_response, and drives the outgoing resources.](../assets/diagrams/server-world.svg)

**Headers without a host.**  `Request`/`Response` headers are
`Map<String, String>`, and a `Map` is the module's own code (Section
9.4.3).  The library's `vera_request` builds the request's and its
`vera_response` reads the response's, so the adapter passes arrays and
imports nothing for them.  Handlers use `map_new` / `map_insert` / `map_get`
etc. unchanged, and every `Map` and `Set` instance runs as it does on
the core target.

**What the host reads.**  The adapter answers 400 to a request the
library's `vera_request` refuses and 500 to a response its
`vera_response` refuses, so the rules of Section 9.5.6 that the library
states hold here as they do under `vera serve`.  The host reads the
request off the wire before the adapter runs, and `wasmtime serve`
refuses the header lines and the paths `vera serve` refuses.  It differs
in these:

- `Host`, `Connection` and `Transfer-Encoding` do not reach the handler.
- A request with no `Host` is answered 500, in HTTP/1.0 too, and a second
  `Host` is accepted.
- A malformed `chunked` body, or a body that ends early, is answered 500.
- One `Content-Length` sent twice is accepted, a `Transfer-Encoding`
  beside a `Content-Length` is read as `chunked`, and a coding under
  `chunked` is left on the body.
- The body has no limit of its own; the module's memory bounds it.
- A body is sent `chunked`, with no `Content-Length` unless the handler
  gives one, so the answer to a `HEAD` has none either.

**Server-world surface.**  The handler may use `IO.print` /
`IO.stderr` (routed to the serve host's console), `IO.time` /
`IO.sleep`, the `Random` family, `Map` and `Set`, and the pure
language.  `IO.read_line` / `read_char` / `read_stdin_byte` /
`read_key_byte` / `read_file` / `write_file` / `read_bytes` /
`write_bytes` / `get_env` /
`args` / `exit` are rejected
with a diagnostic: the wasi:http proxy world provides no stdin,
filesystem, or environment (the imports do not link under stock
`wasmtime serve`).

**Limits** (each a diagnostic or documented cap, never silent):
request and response bodies are buffered, not streamed; request
headers share the fixed arena (roughly 63 KiB combined); a response
status or header Section 9.5.6 refuses answers 500 rather than
trapping the server.  Handler `IO.print` output is line-buffered by
the `wasmtime serve` host: a print whose content has no trailing
newline is held until a subsequent newline is written (and is lost on
shutdown if none ever is), so end each log line with `\n`.  (The
native `vera serve` driver does not buffer this way.)

**What the component needs of its host.**  `wasmtime serve` allocates
from fixed pools by default, and refuses at load a component that does
not fit its limits for one module or component.  A server component needs
one linear memory and one function table, whatever the program holds,
which is what wasmtime's defaults allow:

| Limit | wasmtime's default | A server component |
|-------|--------------------|--------------------|
| Function tables a module defines | 1 | 1 |
| Linear memories a module defines | 1 | 1 |
| Entries in a table | 20,000 | 32, and one for each lifted closure, the library's included |
| Bytes a memory may grow to | 4 GiB | at most 2 GiB, where the heap ends |
| Core instances, tables and memories in a component | unlimited | 2, 1 and 1 |
| Bytes of a core instance's or component instance's metadata | 1 MiB | a few KiB, growing with the closures and exports |

A module of more than 19,968 closures therefore needs a host with a
higher limit (`wasmtime serve -O pooling-table-elements=N`).

`vera run` cannot execute a server-world artefact (wasmtime-py's
built-in host has no wasi:http support); it fails with a message
pointing at `wasmtime serve`.  The native `vera serve` driver
(Section 9.5.6) is the Python-side way to run the same handler.

## 13.8 Conformance

The dual-target differential in `tests/test_wasi_target.py` runs every
deterministic run-level conformance program under both targets and
requires byte-identical stdout/stderr.  The programs it skips use host
families outside the target's surface, have no `main`, or depend on
wall-clock time.  A
stock-host smoke test additionally runs the compiled artefact under
the `wasmtime` CLI where installed.
