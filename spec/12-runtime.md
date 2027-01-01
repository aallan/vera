# Chapter 12: Runtime and Execution

## 12.1 Overview

Vera programs compile to WebAssembly (WASM) modules and execute in a host runtime. The reference implementation uses [wasmtime](https://wasmtime.dev/) as the WASM engine. The runtime is responsible for:

- Instantiating compiled WASM modules
- Providing host function implementations for the host-backed effects (`IO`, `Http`, `Random` and the others of Section 12.2.2)
- Managing linear memory (for string constants, heap-allocated ADTs, and arrays)
- Capturing output and state for the caller
- Handling traps and runtime errors

The runtime provides only what is needed to execute the compiled WASM; there is no scheduler. IO operations cover standard output (`print`), standard error (`stderr`), standard input (`read_stdin_byte`, `read_key_byte`, over which the module defines `read_line` and `read_char`), file access (`read_file`, `write_file`, `read_bytes`, `write_bytes`), command-line arguments (`args`), environment variables (`get_env`), time (`time`, `sleep`), and process exit (`exit`). Networking (`Http`), inference (`Inference`), randomness (`Random`) and SQL (`DB`) are host-backed the same way. Memory is managed automatically by a conservative mark-sweep garbage collector compiled into each WASM module (see Section 12.5.4).

## 12.2 WASM Module Structure

A compiled Vera module is a standalone WASM module containing:

### 12.2.1 Exports

Every compilable `public` top-level function is exported by name, unless it leaves `State<T>` unhandled or takes a parameter of type `Never`: such a function, like a `private` one, is compiled into the module but not exported (Section 12.3.3). The entry point for `vera run` is resolved as follows:

1. If `--fn <name>` is provided, call that function.
2. Otherwise, if a `public` function named `main` exists, call `main`.
3. Otherwise, call the first exported function.

A function that step 1 or 2 names and the module does not export is refused, and no other function is called in its place: `main` with `State<T>` unhandled is `E914` (Section 12.3.3).

Functions the backend cannot compile are dropped with an E6xx warning and do not appear in the module's exports: an unsupported parameter or return type, body expression, effect, or `State`/`Exn` type argument, or a call to a function that was itself dropped (E620). `Array<T>` parameters and return values are supported, as `(ptr, len)` pairs. Functions with `String` parameters are supported: the compiler emits a bump allocator and the host CLI allocates string arguments in linear memory before calling the function.

A module also exports items of the runtime, under names that start with `vera.`, which no Vera identifier can spell. Its hosts need its memory, allocator and shadow stack (Sections 12.2.3 and 12.5.4). The global of each `State<T>` cell it uses, `vera.state.` and the name of the cell's type, is there for an embedder or a debugger to read (Section 12.4.2).

### 12.2.2 Imports

The module imports host functions from the runtime for effect operations: `IO.print`, `Http.get`, `Random.random_bits`, and so on bind to host-provided implementations. `State<T>` is not among them: its cells are the module's own globals (Section 12.4.2). No host computes a built-in function: the logarithms and the trigonometric functions (Chapter 9, Section 9.6.10), the regular expressions (Chapter 9, Section 9.6.20) and the `Decimal` functions (Chapter 9, Section 9.7.2) are the standard library's code, compiled into the module, and import nothing. The remaining imports are the runtime's own: the two trap signals, the key of a `String` hash, and what a pending `Future` holds. Each entry in the table below lists its condition; a module only imports what it uses.

| Import | Signature | Condition |
|--------|-----------|-----------|
| `vera.print` | `(i32, i32) -> ()` | Program uses `IO.print` |
| `vera.read_stdin_byte` | `() -> (i32)` | Program uses `IO.read_stdin_byte` or `IO.read_line` |
| `vera.read_key_byte` | `() -> (i32)` | Program uses `IO.read_key_byte` or `IO.read_char` |
| `vera.read_bytes` | `(i32, i32) -> (i32)` | Program uses `IO.read_bytes` or `IO.read_file` |
| `vera.write_bytes` | `(i32, i32, i32, i32) -> (i32)` | Program uses `IO.write_bytes` or `IO.write_file` |
| `vera.args` | `() -> (i32, i32)` | Program uses `IO.args` |
| `vera.exit` | `(i64) -> ()` | Program uses `IO.exit` |
| `vera.get_env` | `(i32, i32) -> (i32)` | Program uses `IO.get_env` |
| `vera.sleep` | `(i64) -> ()` | Program uses `IO.sleep` |
| `vera.time` | `() -> (i64)` | Program uses `IO.time` |
| `vera.stderr` | `(i32, i32) -> ()` | Program uses `IO.stderr` |
| `vera.random_bits` | `() -> (i64)` | Program uses a `Random` operation (Section 12.4.5), or hashes a `String` key in a `Map` or `Set` (Section 12.4.7) |
| `vera.contract_fail` | `(i32, i32) -> ()` | Program has runtime contracts |
| `vera.trap` | `(i32, i32, i32) -> ()` | Program has a named runtime check (Section 12.4.6), or allocates |
| `vera.host_decref_handle` | `(i32, i32) -> ()` | Program holds a host handle (a `Future`) |
| `vera.http_get` | `(i32, i32) -> (i32)` | Program uses `Http.get` |
| `vera.http_post` | `(i32, i32, i32, i32) -> (i32)` | Program uses `Http.post` |
| `vera.async_http_get` | `(i32, i32) -> (i32)` | Program uses `async(Http.get(...))` |
| `vera.async_http_post` | `(i32, i32, i32, i32) -> (i32)` | Program uses `async(Http.post(...))` |
| `vera.async_await` | `(i32) -> (i32)` | Program awaits a `Future` from `async(Http.get(...))` or `async(Http.post(...))` |
| `vera.inference_complete` | `(i32, i32) -> (i32)` | Program uses `Inference.complete` |
| `vera.db_query` | `(i32, i32, i32, i32) -> (i32)` | Program uses `DB.query` |
| `vera.db_execute` | `(i32, i32, i32, i32) -> (i32)` | Program uses `DB.execute` |

Imports are only emitted when the program uses the corresponding effect operation (`IO.*`, `Http.*`, `Random.*`, …). A pure program (`pi()`, `sign`, `clamp`, `sin`, `log`, `regex_match`, arithmetic operators, `Decimal`, `Map` and `Set` operations), and one whose only effect is `State<T>`, imports no effect operation; the only imports it can carry are the two trap signals, `vera.contract_fail` and `vera.trap`, each only when a runtime check calls it (an arithmetic operator the verifier cannot prove in range, for instance, has an overflow check that signals through `vera.trap`), and `vera.random_bits`, when it hashes a `String` key in a `Map` or `Set`.

### 12.2.3 Linear Memory

The module exports its linear memory as `"vera.memory"`. The memory's initial size is the number of 64 KiB pages that holds everything the layout places below the heap (Section 12.5): the string data and, when the program needs the allocator, the GC regions above it; it is at least one page, and the heap grows on demand from there. The host runtime uses this export to read string data for `IO.print` and to write data returned by host functions (e.g., `IO.read_bytes`).

When the program uses IO operations that return strings or ADTs (`IO.read_line`, `IO.read_char`, `IO.read_stdin_byte`, `IO.read_key_byte`, `IO.read_file`, `IO.write_file`, `IO.read_bytes`, `IO.write_bytes`, `IO.args`, `IO.get_env`), the module also exports the `$alloc` function, as `"vera.alloc"`, so the host can allocate memory in the WASM linear memory for return values.

Wherever the module exports `"vera.alloc"`, it also exports `$alloc_n`, as `"vera.alloc_n"`, with the signature `(i64, i32) -> (i32)`: *count* elements of *size* bytes, the product formed in 64 bits, and a request of 2^31 bytes or more refused as `heap_exhausted` by `$alloc`, as a request that large made to `"vera.alloc"` is (Section 12.5.2). A WASI 0.2 component's adapter (Chapter 13) imports it, as `env.alloc_n`, and sizes every block of several cells it allocates through it (the `args` list, the `read_bytes` buffer, a served request's headers and body); a block of one fixed or host-given size it allocates through `alloc`. The Python host and the browser runtime call `"vera.alloc"` alone. They form any product in arithmetic that does not wrap (Python's integers; JavaScript numbers, exact below 2^53), and each passes a size of 2^32 or more as 2^32 − 1 through one function (`_call_alloc`, and the browser runtime's `alloc`), so `$alloc` refuses it rather than receive its remainder modulo 2^32. The two exports are therefore two entries to one decision: neither the hosts nor `$alloc_n` decide what fits, and `$alloc`'s refusal of a request of 2^31 bytes or more is the one place it is decided.

The fire-and-forget operations (`IO.print`, `IO.exit`, `IO.sleep`, `IO.time`, `IO.stderr`) do not allocate: `vera.print`, `vera.stderr`, and `vera.sleep` take only primitive parameters and return nothing; `vera.time` returns an `i64` scalar; `vera.exit` takes an `i64` and returns nothing. Modules that use only these operations do not need `$alloc` exported.

For the memory layout, see Section 12.5.

### 12.2.4 Data Section

String constants are stored in the WASM data section at the start of linear memory (offset 0). The string pool deduplicates identical strings. Each string is stored as raw UTF-8 bytes with no null terminator.

For the string pool implementation, see Chapter 11, Section 11.5.

## 12.3 Host Runtime

### 12.3.1 Wasmtime Integration

The reference runtime uses wasmtime's Python bindings. The execution pipeline is:

![Embedding wasmtime: Engine, Module, Linker and Store, then define the vera.* host functions, instantiate, look up the export, and call it.](../assets/diagrams/wasmtime-embedding.svg)

<details>
<summary>Text version</summary>

```text
Engine → Module(engine, wat) → Linker(engine) → Store(engine)
  → linker.define_func(...)   [register host functions]
  → linker.instantiate(store, module)
  → instance.exports(store).get(fn_name)
  → func(store, *args)
```

</details>

Each execution creates a fresh engine, module, linker, and store. There is no persistent state between invocations.

### 12.3.2 Module Instantiation

The linker resolves all imports before instantiation. If the module imports a host function that the linker has not defined, instantiation fails with an error.

The linker registers host functions before instantiation:
1. IO host functions, registered for each IO operation the module imports (`vera.print`, `vera.read_stdin_byte`, `vera.read_key_byte`, `vera.read_bytes`, `vera.write_bytes`, `vera.args`, `vera.exit`, `vera.get_env`, `vera.sleep`, `vera.time`, `vera.stderr`).
2. Every other host family the module imports, each bound by its own binder (`HOST_BINDERS` in `vera/codegen/api.py`, keyed by the families of `HOST_FAMILIES` in `vera/builtins.py`): the trap signals `vera.contract_fail` and `vera.trap`; `Random`; `Http`, the fused `Async` requests, `Inference` and `DB`; and the wrapper table's handle imports. Each binder defines only the imports of its family the module declares.

### 12.3.3 Entry Point Resolution

After instantiation, the runtime resolves the function to call:

1. If `--fn <name>` is specified, look up `name` in the module's exports. A private function is refused as private, and any other the module does not export for the reason it is not exported.
2. Otherwise, look up `main`. A public `main` the module does not export is refused in the same way.
3. Otherwise, use the first export. A private `main` is no export, so a program with one and another public function runs that function, and `vera run` says so.
4. If no exports exist, raise an error. It says so where `main` is private, and `vera run` lists each function the program declares with the reason no host can call it.

**A function that leaves `State<T>` unhandled is not exported.** Its cell has no value until a handler gives one (Chapter 7, Section 7.5.1), and a call from outside the program has no handler around it. The module holds the function, since the program calls it under a handler, and does not export it, public or not. `vera run`, `vera serve`, the reference runtime's `execute()`, the browser runtime's `call()` and the WASI targets refuse to run it with `E914`, which names the cell and writes the handler. The handler goes in the function's own body, which is right for `main` and `handle` too, the functions a host calls by name; for an instance of a generic function it goes around a call. `vera test` gives the same diagnostic, as a warning, for a function it would otherwise run: one with an obligation the verifier did not prove and, under `--distrust`, one the verifier proved. It gives none for a function it has no reason to run: a proved one without `--distrust`, and one whose contracts are trivial. Where a program declares no `main` and exports nothing, the first such function is refused in place of step 4's error. A module whose public functions are all of this kind compiles: its importers call them.

**A function that takes a parameter of type `Never` is not exported.** The type has no value (Chapter 2, Section 2.2), so no host has an argument to give. The program may call it, with an expression that never returns, and the module holds it. Every host above refuses to run it with `E909`.

The module records each public function it does not export, with the reason, in a custom section named `"vera.unexported"`: a JSON object, from the function's name to the text of the diagnostic, with its `Fix:` where it has one. The functions are the public ones of the program's own file, and the instances of its public generic functions under their own names. The reason is that the function leaves `State<T>` unhandled, that it takes a `Never`, or that code generation dropped it (Section 12.2.1). A private function is never in the section, and a module that exports every such function has none. A host that holds the module alone, as the browser runtime does, reads the reason there.

Arguments are passed as WASM values. The CLI parses string arguments to integers or floats based on the function's WASM parameter types.

## 12.4 Host Function Bindings

### 12.4.1 IO Operations

The IO effect provides eleven host function bindings. Each is imported only when the program uses the corresponding `IO.*` qualified call. `IO.read_file` and `IO.write_file` are not among them: the standard library defines them over `IO.read_bytes` and `IO.write_bytes` (Chapter 9, Sections 9.1.2 and 9.5.1), so a program that uses one imports the byte operation beneath it.

#### 12.4.1.1 IO.print

**Import:** `(import "vera" "print" (func $vera.print (param i32 i32)))`

**Parameters:**
- `ptr` (i32): byte offset into linear memory where the string data begins.
- `len` (i32): length of the string in bytes.

**Behaviour:**
1. Read `len` bytes from linear memory starting at offset `ptr`.
2. Write those bytes to standard output, unchanged (Chapter 9, Section 9.5.1). The host does not decode or encode them, and translates no line ending. The one exception is a Python stream that takes text only (Section 12.6.4).

The bytes are captured in a buffer so the caller can inspect them programmatically (e.g., in tests). The `ExecuteResult` returned by `execute()` includes a `stdout` field, the text of all the captured bytes (Section 12.6.4).

#### 12.4.1.2 IO.read\_line and IO.read\_stdin\_byte

`IO.read_line(())` has no import of its own. It is the library function `io_read_line`, compiled into the module, which reads with `IO.read_stdin_byte` and decides where the line ends and whether its bytes are text (Chapter 9, Section 9.5.1). No host splits or decodes standard input.

**Import:** `(import "vera" "read_stdin_byte" (func $vera.read_stdin_byte (result i32)))`

**Returns:** `i32`: `0` to `255` for the byte read, `-1` at end of input, or otherwise a heap pointer to a `Result.Err` ADT holding the failure's own sentence (tag=1, str\_ptr, str\_len), which the host allocates. The module's `$host_byte_result` makes the operation's `Result<Byte, String>` from it, putting `stdin: ` before that sentence (Chapter 11).

**Behaviour:**
1. If `execute()` was given `stdin` (a `str`, read as its UTF-8 bytes, or `bytes`), take its next byte. A `str` holding a lone surrogate has no UTF-8 bytes, and `execute()` refuses it with `ValueError` before the program runs.
2. Otherwise, if standard input is a Windows console, read one byte through CPython's console reader, the raw reader beneath `sys.stdin` (`io._WindowsConsoleIO`; Chapter 13, Section 13.6).
3. Otherwise read one byte from the descriptor of the process's standard input, with one `read` of one byte, unbuffered, so the bytes after it stay in the stream. A terminal is read as it is: a cooked line on a Unix terminal, where Ctrl-D at the start of a line is the end of input.
4. Return the byte, `-1` for an empty read, or an `Err` holding the failure's own sentence.

Both reads are beneath `sys.stdin`'s own buffers, so bytes an embedding program has already read into `sys.stdin` are not there to read: a caller that has read from `sys.stdin` passes the rest of its input through `execute(stdin=...)`.

One call reads one byte: the host keeps no buffer, so a child process that shares the stream reads from where the program stopped.

#### 12.4.1.3 IO.read\_file

No import. `IO.read_file(p)` is the library function `io_read_file`, compiled into the module: it calls `vera.read_bytes` (Section 12.4.1.12) and decodes the bytes with `bytes_to_string`'s inline code (Chapter 9, Sections 9.5.1 and 9.6.11). No host decodes a file's bytes.

#### 12.4.1.4 IO.write\_file

No import. `IO.write_file(p, s)` is the library function `io_write_file`, compiled into the module: it calls `vera.write_bytes` (Section 12.4.1.13) with `string_to_bytes(s)` (Chapter 9, Section 9.5.1). No host encodes a string.

#### 12.4.1.5 IO.args

**Import:** `(import "vera" "args" (func $vera.args (result i32 i32)))`

**Returns:** `(ptr, count)`, an Array\<String\> pair (pointer to element data and element count).

**Behaviour:**
1. Retrieve the command-line arguments (passed via `execute(cli_args=...)` or from the CLI `--` separator).
2. For each argument string, allocate memory in the WASM module and copy the UTF-8 bytes.
3. Allocate backing storage for the array: `count * 8` bytes (each element is a `(ptr, len)` pair of two i32 values).
4. Return `(backing_ptr, count)`.

#### 12.4.1.6 IO.exit

**Import:** `(import "vera" "exit" (func $vera.exit (param i64)))`

**Parameters:**
- `code` (i64): the exit status, from 0 to 255.

**Precondition:** `requires(0 <= @Int.0 && @Int.0 <= 255)`. POSIX gives a parent that waits for a process the low 8 bits of its status and no more, so 0 to 255 is the range every process host can report exactly: a wider status reads as another one, and `IO.exit(256)` would report success. A call owes the clause as a call of any function owes its precondition (Chapter 6, Section 6.4.2): it is proved, refused (`E501`) or checked at run time (`E532`). The check runs in the module, before the import is called, so no host is handed a status outside the range.

**Behaviour:**
1. Record the exit code for later reporting, and return.

As with `contract_fail`, the WASM code always follows a `call $vera.exit` with `unreachable`, which ends the program: a trap passes every exception clause of the module, so no handler intercepts an exit (Chapter 11, Section 11.8.5). A host that has recorded an exit code reads the trap that follows as that exit and reports no failure. `execute()` returns an `ExecuteResult` with `exit_code` set to the recorded value, and the CLI uses it as the process exit code.

#### 12.4.1.7 IO.get\_env

**Import:** `(import "vera" "get_env" (func $vera.get_env (param i32 i32) (result i32)))`

**Parameters:**
- `name_ptr` (i32): byte offset of the environment variable name.
- `name_len` (i32): length of the name in bytes.

**Returns:** `i32`, a heap pointer to an `Option<String>` ADT value.

**Behaviour:**
1. Decode the variable name from linear memory.
2. Look up the variable in the environment (from `execute(env_vars=...)` or `os.environ`).
3. If found: construct an `Option.Some` ADT containing the value as a String (tag=1, str\_ptr, str\_len). Return the heap pointer.
4. If not found: construct an `Option.None` ADT (tag=0). Return the heap pointer.

#### 12.4.1.8 IO.sleep

**Import:** `(import "vera" "sleep" (func $vera.sleep (param i64)))`

**Parameters:**
- `ms` (i64): duration to pause, in milliseconds. Treated as `Nat` (non-negative).

**Behaviour:**
1. If `ms <= 0`, return immediately.
2. Otherwise, block the current thread for approximately `ms` milliseconds before returning. Every `Nat` is a duration: a host whose clock counts fewer milliseconds than `ms` sleeps in steps, and does not stop the program.

Precision is host-dependent. The Python runtime uses `time.sleep`, in steps of at most `2^31 - 1` milliseconds. The browser runtime busy-waits on `performance.now()` because `Atomics.wait` is not available on the main thread, so long sleeps block rendering and should be avoided in the browser.

#### 12.4.1.9 IO.time

**Import:** `(import "vera" "time" (func $vera.time (result i64)))`

**Parameters:** none (the `Unit` argument at the Vera level is erased at the WASM boundary).

**Returns:** `i64`, the current Unix timestamp in milliseconds (non-negative, treated as `Nat` at the Vera level).

**Behaviour:** Return `floor(current_time_in_milliseconds_since_1970)`. The Python runtime uses `time.time()`; the browser uses `Date.now()`.

#### 12.4.1.10 IO.stderr

**Import:** `(import "vera" "stderr" (func $vera.stderr (param i32 i32)))`

**Parameters:**
- `ptr` (i32): byte offset of the message in linear memory.
- `len` (i32): length of the message in bytes.

**Behaviour:**
1. Read `len` bytes from linear memory starting at offset `ptr`.
2. Write those bytes, unchanged, to the runtime's stderr sink: by default the host's standard error (Python) or a capture buffer (browser). Tests can opt in to capture via `execute(capture_stderr=True)`, which routes writes to `ExecuteResult.stderr`.

No line terminator is added; callers include `\n` if they want one. Mirrors `IO.print` but for the stderr stream.

#### 12.4.1.11 IO.read\_char and IO.read\_key\_byte

`IO.read_char(())` has no import of its own. It is the library function `io_read_char`, compiled into the module, which reads with `IO.read_key_byte` and decides where the character ends and whether its bytes are text (Chapter 9, Section 9.5.1).

**Import:** `(import "vera" "read_key_byte" (func $vera.read_key_byte (result i32)))`

**Returns:** `i32`, as `vera.read_stdin_byte` returns it (Section 12.4.1.2).

**Behaviour:**
1. If `execute()` was given `stdin`, take its next byte, as `vera.read_stdin_byte` does.
2. Otherwise, if standard input is a Windows console, read one key with `msvcrt.getwch()`, encode it as UTF-8, return its first byte, and hold its other bytes for the next calls (Section 12.9.3 names this the one place a host holds input).
3. Otherwise, if standard input is not a Unix terminal, read one byte of it, as `vera.read_stdin_byte` does.
4. Otherwise, on a Unix terminal, enter cbreak mode (no line buffering, no echo, `ISIG` kept, so Ctrl-C still interrupts) with `TCSANOW`, read one byte, and restore the mode in a `finally`. `TCSANOW` matters: entering cbreak with `TCSAFLUSH`, `tty.setcbreak`'s default, discards the input the terminal holds, which is the rest of a key of several bytes, so the next call would wait for a key the user has already pressed. A `\x04` read in cbreak (Ctrl-D) is the end of input, `-1`.
5. Return the byte, `-1` at end of input, or an `Err` holding the failure's own sentence.

A byte held from a console key is returned before the console is read again, by either operation.

#### 12.4.1.12 IO.read\_bytes

**Import:** `(import "vera" "read_bytes" (func $vera.read_bytes (param i32 i32) (result i32)))`

**Parameters:**
- `path_ptr` (i32): byte offset of the file path string.
- `path_len` (i32): length of the file path in bytes.

**Returns:** `i32`, a heap pointer to a `Result<Array<Byte>, String>` ADT value.

**Behaviour:**
1. Decode the file path from linear memory.
2. Attempt to read the file's bytes, whole and unchanged.
3. On success: allocate a block of the file's length with `$alloc`, copy the bytes into it, one byte per element, and construct a `Result.Ok` ADT containing the array (tag=0, arr\_ptr, arr\_len), the layout of an `Ok` holding a `String`. An empty file gives the empty array, `(0, 0)`. Return the heap pointer.
4. On failure: construct a `Result.Err` ADT containing the error message (tag=1, str\_ptr, str\_len). Return the heap pointer.

#### 12.4.1.13 IO.write\_bytes

**Import:** `(import "vera" "write_bytes" (func $vera.write_bytes (param i32 i32 i32 i32) (result i32)))`

**Parameters:**
- `path_ptr` (i32): byte offset of the file path string.
- `path_len` (i32): length of the file path in bytes.
- `data_ptr` (i32): byte offset of the array's first element.
- `data_len` (i32): the array's length, which is its length in bytes.

**Returns:** `i32`, a heap pointer to a `Result<Unit, String>` ADT value.

**Behaviour:**
1. Decode the file path from linear memory, and read the array's bytes.
2. Attempt to write the bytes to the file, unchanged.
3. On success: construct a `Result.Ok` ADT with tag=0 (no payload for Unit). Return the heap pointer.
4. On failure: construct a `Result.Err` ADT containing the error message (tag=1, str\_ptr, str\_len). Return the heap pointer.

### 12.4.2 State\<T\>

**Imports:** None. **Export:** one mutable global per concrete state type:

```wat
(global $state_Int (export "vera.state.Int") (mut i64) (i64.const 0))
```

**State cells:** The module holds one mutable global per concrete `State<T>` type, and no host holds a cell. The global is the current cell: `get` reads it and `put` writes it. A cell has no default value: its first value is the one a handler in the program gives (Chapter 7, Section 7.5.1). WebAssembly requires an initialiser on a global, so each has `const 0`. That is no value of the cell, and no program can read it: every `get` runs under a handler, which has set the global.

**The exported global:** The module exports each cell's global, for an embedder or a debugger to read. The reference runtime and the browser runtime do not report it or set it: a program gives a value out by returning it or printing it. The global's value is a live cell only while a handler of the cell is active, and is then the innermost one's: during the handled body, and after a call that ended at `IO.exit` or at a trap inside it. At any other time it has no meaning: before a handler and after one, whether the call returned or ended at an `IO.exit` or a trap there. A host MUST NOT write it.

**Type mapping:**
| Vera State Type | WASM Type |
|----------------|-----------|
| `State<Int>` | `i64` |
| `State<Nat>` | `i64` |
| `State<Bool>` | `i32` |
| `State<Byte>` | `i32` |
| `State<Float64>` | `f64` |
| `State<T>`, `T` a compound type (`Option<Int>`, `Tuple<Int, Int>`), a `data` type, a `Map` or a function type | `i32` (heap pointer) |

The export's name is `vera.state.` and the compiler's name for the cell's type:

| Cell type | Name | Example |
|-----------|------|---------|
| A type with no alias, refinement or imported declaration in it | The type as Vera writes it | `State<Option<Int>>` exports `vera.state.Option<Int>` |
| An alias | The name of the type it resolves to, whose cell it shares | with `type Count = Int`, `State<Count>` exports `vera.state.Int` |
| An alias of a refinement | The base type and the predicate, in braces | with `type Pos = { @Int \| @Int.0 > 0 }`, `State<Pos>` exports `vera.state.{Int\|@Int.0 > 0}` |
| A function type | Its parameters, result and effects | with `type F = fn(Int -> Int) effects(pure)`, `State<F>` exports `vera.state.fn(Int -> Int) effects(pure)` |
| A `data` type that an imported module declares | `mod$`, the module's path and the declaration's name, joined by `$` | the type `Box` of module `box` exports `vera.state.mod$box$Box` |

An embedder reads the names from the module's exports and never builds one. A cell whose value is a `(ptr, len)` pair (`String`, `Array<T>`) or has no representation (`Unit`, `Never`) is refused at check (`E340`, Chapter 7, Section 7.5.1).

**Handlers:** A `handle[State<T>]` saves the global's value on entry, sets the global to its own initial value, and puts the saved value back on each way out of its body (Chapter 11, Section 11.11.1). A nested handler of the same type therefore has its own cell, and after a call each global holds what it held before it, unless the program ended at `IO.exit` or at a trap inside a handler.

Multiple independent state types can coexist; each has its own global.

**Garbage collection:** The global of a cell that holds a heap pointer is a root of the collector, and the value a handler saved is rooted by a shadow-stack slot (Section 12.5.4).

### 12.4.3 Contract Violations

**Import:** `(import "vera" "contract_fail" (func $vera.contract_fail (param i32 i32)))`

**Parameters:**
- `ptr` (i32): byte offset into linear memory where the violation message begins.
- `len` (i32): length of the violation message in bytes.

**Behaviour:**
1. Read `len` bytes from linear memory starting at offset `ptr`.
2. Decode the bytes as UTF-8.
3. Store the decoded message for later reporting.

The WASM code always follows a `call $vera.contract_fail` with `unreachable`, causing a WASM trap. The host runtime catches the trap and converts it to an informative error using the stored violation message.

The import is emitted when the program contains a runtime contract check, and code generation emits one for every non-trivial contract it can express, whatever the verifier's tier (Section 11.8): a contract the verifier proved statically is checked at run time as well. A program with no such check does not import `contract_fail`.

### 12.4.4 Markdown Operations

The five Markdown functions (`md_parse`, `md_render`, `md_has_heading`, `md_has_code_block` and `md_extract_code_blocks`, Chapter 9, Section 9.7.3) import nothing from the host: they are Vera source in the standard library's `markdown` file, compiled into a module that calls them (Chapter 9, Section 9.1.2), and the `MdBlock` and `MdInline` values they read and build are the module's own (Sections 9.3.5 and 9.3.6).

### 12.4.5 Random Operations

The host supplies random bits and nothing else. What integer, float or boolean some bits make is defined in the standard library (`vera/library/random.vera`; Chapter 9, Section 9.1.2) and compiled into the module, so every host makes the same value of the same bits. None of these operations allocates or returns heap data, so modules that use only `Random` (alongside e.g. arithmetic) do not need `$alloc` exported.

A **word** below is one result of `vera.random_bits`. Its **low `k` bits** are the remainder of the word by `2^k`, a number from `0` to `2^k - 1`.

#### 12.4.5.1 Random.random\_bits

**Import:** `(import "vera" "random_bits" (func $vera.random_bits (result i64)))`

**Parameters:** none (the `Unit` argument at the Vera level is erased at the WASM boundary).

**Returns:** `i64`, 64 fresh random bits at each call.

**Behaviour:** The Python runtime returns eight bytes of `os.urandom`; the browser runtime fills a `BigInt64Array` of one element with `crypto.getRandomValues`; a WASI component's adapter returns `wasi:random/random.get-random-u64` (Chapter 13, Section 13.4). Each is its platform's cryptographic source. A host MUST return bits that are uniform and independent from one call to the next. The import is emitted when the program uses any `Random` operation, and when it hashes a `String` key in a `Map` or `Set` (Section 12.4.7).

#### 12.4.5.2 Random.random\_int

No import. `Random.random_int(low, high)` is the library function `random_int`, which declares `requires(@Int.1 <= @Int.0)` (`low <= high`) and `ensures(@Int.result >= @Int.1 && @Int.result <= @Int.0)`. A call whose bounds are the wrong way round stops the program with the precondition's own message, on every host.

**Behaviour:** With a uniform source, a word that is accepted gives each of the `n = high - low + 1` integers of the range with the same chance, and a draw that accepts no word gives `low`. Words are accepted by these rules:

1. When `n` is at least `2^63`, words are drawn until one, read as an `Int`, is between `low` and `high`. That word is the result.
2. Otherwise the low 63 bits of each word drawn, `w`, are tested against the greatest multiple of `n` that is at most `2^63`. The first `w` below it gives the result, `low + (w mod n)`. A `w` at or above it is rejected, because the values it would give would be more likely than the rest.

Each word is accepted with a chance of at least one half, whatever the bounds. The function is total, so a draw reads at most 128 words and is `low` if it rejects them all. With a uniform source that happens with a chance of at most `2^-128`; with a source that returns one rejected word for ever, it is how the call ends.

#### 12.4.5.3 Random.random\_float

No import. `Random.random_float(())` is the library function `random_float`: the low 53 bits of one word, divided by `2^53`. Every multiple of `2^-53` in `[0.0, 1.0)` is as likely as every other, and the division is exact.

#### 12.4.5.4 Random.random\_bool

No import. `Random.random_bool(())` is the library function `random_bool`: `true` when the low bit of one word is `1`.

No determinism or seeding API is offered.

### 12.4.6 Named Traps

**Import:** `(import "vera" "trap" (func $vera.trap (param i32 i32 i32)))`

**Parameters:**
- `kind` (i32): the trap kind's code: `1` `overflow`, `2` `nat_guard`, `4` `nat_underflow`, `5` `assertion_failed`, `6` `index_out_of_bounds`, `7` `string_index_out_of_bounds`, `8` `float_conversion`, `9` `heap_exhausted`, `10` `uncaught_exception` (`TRAP_KINDS` in `vera/trap_registry.py`).
- `ptr` (i32), `len` (i32): the check's own message in linear memory, as for `contract_fail`; both zero for a kind whose checks carry no message of their own.

**Behaviour:**
1. When `len` is non-zero, read `len` bytes from linear memory at `ptr` and decode them as UTF-8.
2. Store the kind and the message for later reporting.

As with `contract_fail`, the WASM code always follows a `call $vera.trap` with `unreachable`, and the host reports the trap under the stored kind: its message, or the kind's own description when it carries none, and the kind's Fix paragraph (Section 12.7.1).  One import carries every kind, so a new named check needs a code rather than an import of its own.  The import is emitted when the program contains a named runtime check (Chapter 11, Section 11.8.5) or allocates: the allocator reports heap exhaustion through it.

### 12.4.7 The String Hash's Key

No import of its own. The module calls `vera.random_bits` (Section 12.4.5.1) twice, on its first `String` hash, and keeps the two words as the 128-bit key its `Map` and `Set` hash `String` keys under for the rest of the instantiation (Chapter 9, Section 9.4.3).  It does so when the program hashes a `String` key in a `Map` or `Set`, including the maps a host builds through the module's exports (an HTML element's attributes and a request's headers) and the objects `json_parse` builds in the module.

## 12.5 Memory Model

### 12.5.1 Linear Memory Layout

![Linear memory layout: string constants, the 16 KiB first chunk of the GC shadow stack, the 64 KiB mark worklist, the 64 KiB wrapper table a program holding host-backed values carries, and the heap growing toward higher addresses in memory that memory.grow extends.](../assets/diagrams/memory-layout.svg)

<details>
<summary>Text version</summary>

```text
┌──────────────────────────────────┐  offset 0
│  String constants (data section) │
├──────────────────────────────────┤  stack_base (data_end rounded up
│  GC shadow stack, first chunk    │    to a multiple of 16384)
│  (16384 bytes)                   │
├──────────────────────────────────┤  stack_base + 16384
│  GC mark worklist (65536 bytes)  │
├──────────────────────────────────┤  stack_base + 81920
│  GC wrapper table (65536 bytes)  │
│  (only with host-backed values)  │
├──────────────────────────────────┤  stack_base + 147456
│  Heap-allocated data             │
│  (ADTs, closures, arrays, and    │
│  the shadow stack's next chunks) │
│  ↓ grows toward higher addresses │
├──────────────────────────────────┤
│  (unused)                        │
└──────────────────────────────────┘  grows with memory.grow
```

</details>

String constants occupy the lowest addresses, with the scratch an entry point's exception boundary builds its message in (Chapter 11, Section 11.8.5). The GC shadow stack's first chunk follows the string data, at `stack_base`, the first multiple of 16384 at or above `data_end` (16384 itself when there is no data, since address 0 ends the chain below): 16384 bytes, an 8-byte header and 4094 roots. The stack is a chain of chunks, each 16384 bytes and aligned to 16384. A chunk's header holds the address of the chunk after it (0 when none is linked yet) and the heap block that holds it (0 for the first chunk). A push that finds its chunk full links the next chunk, a heap block of twice the chunk's size with the chunk aligned inside it, or moves into the chunk already linked there. A chunk once linked is kept for the rest of the run, so a saved `$gc_sp` always names a chunk on the chain. The stack has no size of its own: a program may hold as many roots as its heap has room for chunks, and one whose memory runs out reports `heap_exhausted` (Section 12.4.6). A recursion runs until the engine's call stack runs out, as `stack_exhausted` (Section 12.7.1). The mark worklist follows the first chunk: 65536 bytes, 16384 entries. A program that holds host-backed values (pending async requests) has the wrapper table next: 65536 bytes, 4096 entries of 16 bytes. That region is the table's first home, not its limit: when a collection the table starts leaves it more than half full, the table moves to a heap block twice its size, so a program may hold as many host-backed values at once as its heap holds, and one whose memory runs out reports `heap_exhausted` (Section 12.4.6). The heap grows toward higher addresses from `$heap_ptr`'s initial value: `stack_base + 81920`, or `stack_base + 147456` with the wrapper table. The GC infrastructure (shadow stack, worklist, wrapper table and heap offset) is only emitted when the program needs the allocator (Section 12.5.2).

### 12.5.2 Allocator

The heap uses a bump allocator with a free-list overlay. A mutable WASM global `$heap_ptr` tracks the next free byte. Every allocation prepends a 4-byte header before the payload:

```text
Header (i32 at ptr - 4):
  bit 0:     GC mark flag (0=white, 1=black)
  bit 1:     extendable flag (an extendable block, below)
  bit 2:     0
  bits 3-31: payload size in 4-byte words (a request of 2^31 bytes or more traps)
```

The header records the payload's size rounded up to a whole word, so `header.size`, the size it states, is `(header & ~7) >> 1`: a multiple of 4, and at most 3 bytes more than the request. The collector reads a size only to bound the words it scans (each word at an offset below the size) and to step to the next block (the span, `align_up(header.size + 4, 8)`), and the rounded size gives both the same answers as the exact one, so the size's two low bits, which are 0, hold the flag and a spare bit. `vera/heap_layout.py` holds the layout, and the compiler and every host read it from there.

The internal `$alloc(payload_size)` function:

1. Computes `total = align_up(payload_size + 4, 8)` (header + payload, 8-byte aligned).
2. Searches the free list, from where the last search took a block or reached the list's end (from the head after each collection), for the first block with `header.size >= payload_size`; between two collections the searches together visit each free block at most once, and step 3 adds at most one pass of the list each time it is reached, so their cost is linear in the list, not in the list times the allocations. A free block's header states its whole payload, its span less the 4-byte header, so a block fits exactly when its span is at least `total`. If found, unlinks it, writes `payload_size`, rounded up to a word, into its header, and returns the payload pointer. A block spans `align_up(header.size + 4, 8)` bytes, so a found block's span and `total` are multiples of 8; when the block's span is longer than `total`, the rest becomes a free block of its own, with its own header, in the found block's place on the free list. A reused block is therefore never more than the 7 bytes of alignment slack longer than the request, as a bump allocation is, and a small value allocated after a larger block was freed holds only its own bytes.
3. If `heap_ptr + total`, with the mark bitmap's room for a heap that ends there (Section 12.5.4), exceeds available memory, first searches the free list from its head up to where step 2's search started, so that no free block is passed over, and takes the first block that fits as step 2 does. If none fits, triggers `$gc_collect`, applies the growth rule of Section 12.5.4, and retries the free list from its head. So `$alloc` collects, or grows memory, for a request only when no block on the free list fits it.
4. If still insufficient, calls `memory.grow` for the pages that the request, with the mark bitmap's room for the heap it ends, lacks.
5. Stores the header at `heap_ptr`, advances `heap_ptr` by `total`, and returns `heap_ptr_old + 4`.

A block `$alloc` hands out has its extendable flag clear, and every byte of its span past the header is zero, whatever the memory held before. So a word its builder does not write (the gap before an aligned field, the slack after the payload) never holds the address of an earlier block, which the collector would follow. `$alloc` clears that span just before it returns, whether the block came from the free list or from above `$heap_ptr`. The memory above `$heap_ptr` is not zero between allocations: a collection builds its mark bitmap there (Section 12.5.4), and the walk that ranks a `decreases` measure over a data type keeps its stack there.

**Sizing a result.** The size of every block a built-in allocates for its result (an array, a string, a map's node) is computed in one function, `$alloc_n(count: i64, size: i32) -> i32`, which allocates *count* elements of *size* bytes each. A count that is a sum of lengths is summed in i64, each length widened from its unsigned i32 first, so the sum cannot wrap. `$alloc_n` forms `count × size` in 64 bits. A product below 2^31 is passed to `$alloc` as it is. A product of 2^31 or more, and any count of 2^31 or more with a non-zero size, is passed to `$alloc` as exactly 2^31, which `$alloc` refuses as `heap_exhausted` (Section 12.4.6), the same refusal as a request that large made to `$alloc` itself. A zero size asks for nothing, whatever the count. So no size is reduced modulo 2^32 on its way to `$alloc`: a built-in that formed `count × size` or a sum of lengths in 32 bits was handed a block smaller than the elements it then wrote. `$extend`'s new block is sized through `$alloc_n` too. Every array that is not empty lies in a block sized this way, by `$extend`, or by a host's `alloc`, for at least its length times its element's size (Chapter 11, Section 11.12.1), and an empty array has length 0, so no array's length times its element's size reaches 2^31: the bound the verifier assumes of every array, with an element size no larger than the element's own (Chapter 9, Section 9.6.1).

**Copying.** The module holds one function that copies bytes, `$copy(dst, src, n)`. Every run of bytes a built-in or a runtime function copies unchanged (a slice, a concatenation, a split, a join, a repetition, a pad's fill, a sort's first copy of its array, a map's node, a table's move) is copied by it, so those bytes are counted in one place. A built-in that transforms bytes as it writes them (an encoding or a decoding, an escape) writes them itself.

**Extending a value.** A value of type `String` or `Array<T>` is an address and a length (Section 12.5.1), and the address of one held in the heap is always its block's payload address: no built-in returns an address inside a block, since the collector keeps a block alive through that address alone (a slice, a split and a trim copy). The built-ins that build a value from another one and bytes after it (`string_concat`, and so string interpolation, `array_append`, `array_concat` and `string_pad_end`) extend it through one runtime function, `$extend(p, n, k)`: *p* and *n* are the left value's address and its length in bytes, *k* the bytes to follow, and it returns a block whose first *n* bytes are the value's, with room for *k* more, which the built-in writes before it allocates again.

An extendable block is one `$extend` made. Its payload holds the value's bytes, then spare capacity, then, in its last 4 bytes, its **used length**: the length in bytes of the longest value whose address is that block. Its capacity is the payload's size less those 4 bytes.

```text
Extendable block (header bit 1 set):
  payload + 0:         the bytes of the block's values (used length of them)
  payload + used:      spare capacity, never read
  payload + capacity:  the used length (i32)
```

`$extend` extends **in place**, returning *p*, exactly when *p* is in the heap (`$gc_heap_start` to `$heap_ptr`), *n* is not 0, *p*'s block is extendable, its used length is *n*, and `n + k` is at most its capacity; it then sets the used length to `n + k`. Otherwise it allocates a new extendable block, copies the *n* bytes into it with `$copy`, and sets its used length to `n + k`. The new block's capacity is `n + k` rounded up to a word, or `2 × (n + k)` rounded up to a word when the left value was the newest value of a full extendable block (its used length was *n* and the capacity was short) and the grown block fits below the heap's ceiling (below), so a sequence of extensions of the newest value copies each byte a constant number of times on average and a value built by `n` appends costs `O(n)` bytes copied, not `O(n^2)`. The spare capacity is at most the value's bytes plus 3 (the growth factor is 2). The grown block fits exactly when, bumped from `$heap_ptr`, it would end below the heap's 2^31-byte ceiling, the bound `$alloc` holds every bump to: `heap_ptr + align_up(capacity + 8, 8) < 2^31`, with the grown capacity and its used length and header. Otherwise the capacity is the exact one, so growing never makes a request pass the ceiling that the exact capacity would not, and near the request limit the capacity is the exact one. The built-ins pass `$extend` an *n* and a *k* below 2^31 each (a length a value holds, or a pad's fill below its target, which is below 2^31), so `n + k` is exact in 32 bits. The block is allocated by `$alloc`, through `$alloc_n`, so the mark bitmap's room is kept for it as for any request (Section 12.5.4), and a heap that ends at the ceiling needs 2^25 bytes of it, inside the 2^32 bytes linear memory can hold. Under a memory limit a host sets, the doubled block can need a growth the limit refuses where the exact one would not; the run then stops with `heap_exhausted` from that allocation, after its collection, which is one of the two outcomes Section 12.5.4 allows below a run's unlimited size. A value of `2^31 - 8` bytes or more has no block, and extending to it traps as `heap_exhausted` (Section 12.4.6), as a request that large does in `$alloc`.

Extending in place never changes a value a program can see. Every value whose address is *p* reads only the bytes below its own length, and the used length is the longest of those lengths, since `$extend` is the only code that writes one and sets it to the longest value it returns. So the in-place write lands at or past every such value's end, on bytes no value reads. A value of length *n* held anywhere else (the same value kept twice, an older version of an accumulator, one a closure captured, one stored in an ADT or an array, one a host holds as an address and a length) then finds the used length longer than its own, and extending it copies. A value from another module instance is in another memory and is never passed as an address. A host builds every value it passes through the exported `alloc` (Section 12.3), whose blocks are not extendable, and reads values by address and length alone, so no host reads or writes a header or a used length.

The allocator, GC infrastructure, and `$heap_ptr` global are emitted when the program declares a `data` type, allocates heap data (ADTs, closures, arrays, strings built at run time), uses a host operation that returns heap data, or exports a function taking a `String` or `Array` parameter. Other programs incur zero GC overhead.

### 12.5.3 Alignment

All heap allocations are 8-byte aligned. This ensures correct access for all WASM value types:

| WASM Type | Size | Alignment |
|-----------|------|-----------|
| `i32` | 4 bytes | 4 bytes |
| `i64` | 8 bytes | 8 bytes |
| `f64` | 8 bytes | 8 bytes |

8-byte alignment satisfies all requirements.

### 12.5.4 Garbage Collection

The runtime implements a conservative mark-sweep garbage collector entirely in WASM (no host-side GC logic). A collection runs when an allocation finds no free block that fits it and the bump would pass the heap's usable end, the end of linear memory less the mark bitmap's room (Section 12.5.2, step 3).

![Allocation and collection: $alloc aligns the request, tries the free list, bumps if there is room, and otherwise runs the collector (clear the marks and record each block as an object base; mark from shadow-stack roots, scanning conservatively for object bases and rescanning when a full worklist dropped a push; sweep unmarked blocks onto the free list) before retrying and finally growing memory.](../assets/diagrams/gc-cycle.svg)

**Shadow stack.** WASM does not support stack scanning, so the compiler maintains an explicit shadow stack in linear memory, a chain of chunks (Section 12.5.1). The compiler pushes live heap pointers onto it at function entry (pointer-type parameters), after each `call $alloc` (newly allocated objects), and manages save/restore at function exit. A push tests `$gc_sp`'s offset in its chunk before it stores: at a chunk's end it calls `$gc_push_slow`, which moves into the next chunk, allocating and linking one when none is linked yet. **A push never runs a collection**: `$gc_push_slow` allocates a chunk through `$alloc_with` with its `collect` argument 0, so the allocation takes a free block or grows memory, and `$alloc` is `$alloc_with` with `collect` 1. The choice is an argument, not module state, so a trap inside the allocation leaves nothing that a later call on the same instance reads. A run of pushes is therefore atomic with respect to the collector.

**The rooting rule.** A heap value must be reachable from a root at every collection that runs between its creation and its last use. A root is a shadow-stack slot below `$gc_sp`, the global of a `State<T>` cell that holds a heap pointer (Section 12.4.2), or a word of an object reachable from either; a WASM local or a host's own variable is not a root. Only an allocation can run a collection, and a push never does, so a value held only in a local is safe until the next allocation, and pushing it before that allocation roots it from then on. Its slot roots it until `$gc_sp` is restored to an address at or below the slot. Code may restore `$gc_sp` (to pop) only where no value pushed above the restored address is used after the next allocation, unless something else roots it: a slot below the restored address, an object that is itself rooted and holds it, or a caller that pushes it before it allocates. The compiler keeps the rule this way: an allocation's result is pushed before anything else allocates, a `State` handler pushes the value of the enclosing cell, which it holds in a local while its body runs, an operation that a `State` clause is inlined at pushes its argument, the state the clause's slot holds, and the value a `get` clause resumes with, each before the clause's next code runs, a function whose `ensures` reads `old(State<T>)` pushes its snapshot where it takes it, a caller's frame roots the arguments of an ordinary or indirect call until the callee returns, the arguments of a `return_call`, whose caller has restored `$gc_sp` before the call and whose callee's pushes overwrite the slots that held them, are held only in the callee's locals until its prologue has pushed them all, which no collection can interrupt, and a function's epilogue restores `$gc_sp` and pushes its result back before it returns. A host applies it the same way (Section 12.3): it pushes each value it allocates before its next allocation, and restores the `$gc_sp` it saved only once the values it pushed are stored in a rooted object, returned, or dead.

The cost of a push that never collects is at the memory's limit: a chunk the heap has no free block for grows memory where a collection might have made room, and a push that cannot grow it stops as `heap_exhausted`. Nothing else bounds the shadow stack, so a deep recursion stops only where the engine's call stack ends, as `stack_exhausted`, at a depth that is the host's (it depends on the engine and on the machine's frame sizes, and no program may rely on it), or where memory cannot grow, as `heap_exhausted`. A pop restores a `$gc_sp` saved before the pushes it undoes, never subtracts from it, so it may move back into an earlier chunk. The module holds the one push and exports it as `"vera.gc_push"`: the hosts' own pushes (Section 12.3) and a WASI component's adapter (Chapter 13) call it, and restore the exported `"vera.gc_sp"` to pop. Fifteen globals track the shadow stack and GC state:

| Global | Type | Purpose |
|--------|------|---------|
| `$gc_sp` | `mut i32` | Shadow stack pointer (current top); exported as `"vera.gc_sp"` so host helpers can root pointers they hold |
| `$gc_stack_base` | `i32` | The shadow stack's first chunk (`stack_base`, Section 12.5.1), where the chain starts |
| `$gc_worklist_base` | `i32` | Mark worklist start (`stack_base + 16384`) |
| `$gc_worklist_end` | `i32` | Mark worklist end (`stack_base + 81920`) |
| `$gc_heap_start` | `i32` | Heap start address (`stack_base + 81920`, or `stack_base + 147456` with the wrapper table; Section 12.5.1) |
| `$gc_free_head` | `mut i32` | Free list head pointer |
| `$gc_fl_prev` | `mut i32` | The free block `$alloc`'s next search starts from (Section 12.5.2) |
| `$gc_live` | `mut i32` | The bytes of the blocks the last sweep kept, which the growth rule sizes the free space by |
| `$gc_bm_base` | `mut i32` | Base of the object-base bitmap a collection builds |
| `$gc_rs_lo` | `mut i32` | Header of the lowest object whose child a full mark worklist dropped |
| `$gc_rs_off` | `mut i32` | Word offset in that object at which its push was dropped |
| `$gc_rs_hi` | `mut i32` | Header of the highest object whose child a full mark worklist dropped |
| `$gc_rs_stop` | `mut i32` | Header of the object the last rescan walk stopped in, which the next walk resumes |
| `$gc_rs_stop_off` | `mut i32` | Word offset in that object at which the walk stopped |
| `$gc_rs_below` | `mut i32` | Header of the highest object below that one whose child a full mark worklist dropped since the walk stopped |

The globals of the `State<T>` cells that hold heap pointers (`$state_Option_LInt_R`, for one) are roots beside the shadow stack; a cell of any other type holds no address and is no root.

A program with the wrapper table also has `$gc_wrap_base`, `$gc_wrap_ptr` and `$gc_wrap_end`, all `mut i32`: the table's start, the end of its entries and its end, which start at the region of Section 12.5.1 and move to each heap block the table grows into.

**Collection phases.** The `$gc_collect` function performs these phases:

1. **Clear marks:** Walk the heap linearly from `$gc_heap_start` to `$heap_ptr`, clearing the mark bit in each object header and recording each object's base address in a transient bitmap placed just above `$heap_ptr` (one bit per 8-byte granule, in the room the allocator keeps for it: see "A collection allocates no memory" below), then walk the free list and clear the bit of each block on it: a free block holds no object, so no word that names it, such as an integer equal to its address, marks it or the free chain its first word links on to.
2. **Mark:** Mark the heap block of each chunk on the shadow stack's chain without scanning it, so the sweep keeps it and the drain never scans it. Seed a worklist from the shadow stack's entries that point into the heap: every slot of each chunk before the one `$gc_sp` is in, and that chunk's slots below `$gc_sp`; and from the global of each `State<T>` cell that holds a heap pointer, by the same test. Drain the worklist iteratively: for each object, set its mark bit, then conservatively scan every i32-aligned word in the payload, in an extendable block (Section 12.5.2) only the words wholly inside its used length, so no byte of its spare capacity or of its used length is ever read as part of a pointer and neither needs clearing. A value's pointer is a whole word at a word offset below its length, so the words left out hold none. Any word that looks like a valid heap pointer (correct range and alignment, and recorded in the bitmap as an object base) is pushed onto the worklist. The worklist's size bounds the collector's memory, not the heap it can mark: a push that finds the worklist full is dropped and the object being scanned recorded, and once the worklist empties the recorded objects are scanned again, until a drain drops nothing. A rescan that fills the worklist stops there, and the next resumes the object it stopped in at the word it stopped at, however far below it a later drop moves the recorded range's start; the stretch between the highest such drop and that object holds nothing recorded and is not walked. A root the seed finds no room for is marked where it is and recorded as a dropped push is, so the rescan scans it. Marking therefore completes for any heap the program can allocate, and for any number of roots. A rescan scans every marked object in the recorded range, a chunk's block among them, and there a slot above `$gc_sp` still holding an address an earlier push left, or a word of the block outside its chunk, keeps the object it names, and what that object reaches, for that collection. That only keeps more than it must: a word is taken for a pointer only when it is an object base the bitmap recorded, so nothing live is freed and the mark bit is set only in a real object's header. It happens only in a collection whose worklist filled and whose recorded range covers the chunk's block, and the object is reclaimed by the first later collection that does not rescan that block, or once a push overwrites the slot.
3. **Wrapper table** (only with the wrapper table): when the table is in a heap block, mark that block without scanning it, so the sweep keeps it and its entries mark nothing; then release the host resource of each unmarked wrapper and compact the table. An entry holds the wrapper's header address and its host handle with bit 31 set, so no word of the table is a value step 2 would take for a pointer.
4. **Sweep:** Walk the heap again, linking unmarked objects into the free list for reuse by `$alloc`. A run of adjacent unmarked blocks becomes one free block, whose header states the run's whole payload (a lone unmarked block's header is rewritten the same way, since its object may have asked for up to 7 bytes less than its span), so the pieces step 2 of `$alloc` splits off join their freed neighbours and a larger request fits them again. The free list is in address order, and the sweep sets the starting point of step 2 of `$alloc` back to its head, so after each collection the searches move up the heap from its lowest free block. The sweep also sums the spans of the blocks it keeps, headers included, into `$gc_live`.

**Conservative scanning.** The collector treats any i32 word whose value falls within the heap range, has correct payload alignment and is a recorded object base as a potential pointer. This eliminates the need for type descriptors or GC maps. False positives merely retain dead objects (harmless for mark-sweep).

**A collection allocates no memory.** The mark bitmap's room for a heap that ends at address `top` is ⌈(`top` − `$gc_heap_start`) / 64⌉ bytes, a bit for each 8-byte granule from `$gc_heap_start` to `top`, so an empty heap needs none. `$heap_ptr` plus the room for a heap that ends at `$heap_ptr` never passes the end of linear memory. Memory holds it at instantiation, since it holds the heap's start. Step 5 of `$alloc` bumps `$heap_ptr` only to an end that still holds it (steps 3 and 4). Every growth, the growth rule's and a request's, grows memory to an end that holds it for the heap that growth is for. So the bitmap a collection builds above `$heap_ptr` always fits in memory already there, and a collection never grows memory. A memory limit therefore never stops a collection: `$alloc` raises `heap_exhausted` only after the collection it runs has finished, when the growth its request needs is refused (or the request, or the heap, would pass 2^31 bytes), and never from inside a collection.

**Memory growth.** After the collection step 3 of `$alloc` runs, the heap's free space, the bytes from `$gc_heap_start` to the heap's usable end that no kept block holds, is at least the bytes the collection kept (`$gc_live`). The heap's usable end is the furthest address whose heap, with the mark bitmap's room for it, fits in linear memory. Where the free space is less, `$alloc` grows linear memory by the fewest pages that make it so: the usable end is then at least `$gc_heap_start + 2 × $gc_live`, or 2^31 bytes, the end of the heap (Section 12.5.1), where that is less. Memory then ends at that address plus the bitmap's room for a heap that ends there, rounded up to a whole page. A collection walks a heap at most about twice the free space it leaves, so the collector's work per allocated byte does not grow with the size of a value being built, except where that free space lies in holes too small for the requests that follow.

The rule bounds the memory `$alloc` grows. Linear memory ends at most at the largest of three ends, each rounded up to a page: its initial size (Section 12.2.3); `$gc_heap_start + 2 × L`, or 2^31 where that is less, with the bitmap's room for a heap that ends there, where `L` is the most bytes any collection kept; and the highest `$heap_ptr` the run reaches, with the bitmap's room for a heap that ends there. The collector does not move blocks, so the pages a program needs depend on where its blocks land: a request larger than every free block is bumped past them all, however many bytes they hold together, and then the third end is the largest.

A growth the host refuses (a memory limit it sets) is not an error: `$alloc` goes on to step 4, as it would without the rule, and grows memory by the pages that the request, with the bitmap's room, lacks. Only a refusal there, or a heap that would pass 2^31 bytes, traps as `heap_exhausted` (Section 12.4.6). The shadow stack's push, which never collects, never applies the rule.

**Under a memory limit.** A run completes under any limit at or above the memory the same run ends with when nothing limits it, and does exactly what that run does: every growth it asks for is granted. Below that size, a growth by the rule that the limit refuses falls back to growth by the request, and the run either completes, with the value and output it has without a limit, or stops with `heap_exhausted`, never from inside a collection. Which one it does is not monotone in the limit: a growth that a larger limit grants moves where later blocks land, so a run can complete under one limit and stop under a larger one that is still below its unlimited size. The size is each host's own. No host grows linear memory itself, but under `--target wasi-p2` the component's memory starts larger, by the adapter's arena (Chapter 13), so a program's unlimited size there is not its size under wasmtime or in the browser.

## 12.6 Execution Flow

### 12.6.1 Compilation, Instantiation, and Call

The full pipeline from source to result:

```text
Source (.vera)
  → parse_file()           Lark parse tree
  → transform()            Typed AST
  → typecheck()            Type diagnostics
  → compile()              CompileResult (WAT + WASM bytes)
  → execute()              ExecuteResult (value + stdout + stderr + state)
```

The `compile()` step produces WAT text and assembles it to WASM bytes via `wasmtime.wat2wasm()`. The `execute()` step instantiates the WASM module and calls the specified function.

### 12.6.2 Argument Passing

Arguments are passed to the WASM function as typed values:

- `Int` / `Nat` arguments → `i64` values
- `Bool` / `Byte` arguments → `i32` values
- `Float64` arguments → `f64` values

The command line (`vera run file.vera --fn f -- 42 3.14`) gives each argument as text, one for each parameter that holds a value (a `Unit` parameter takes none). A call given another number of arguments is refused with `E909`, which states how many the declared parameters take: a `String` is one argument, though it is passed as two WASM values. An argument is read by its parameter's declared type, with aliases resolved, and text for a number or a `Bool` is read by the language's own parsing function (§9.6.15), so the command line accepts exactly the text that function accepts, the ASCII white space it strips included:

| Parameter type | How the argument is read |
|---|---|
| `Int` | `parse_int` |
| `Nat` | `parse_nat` |
| `Byte` | `parse_int`, then held to 0 to 255 |
| `Float64` | `parse_float64` |
| `Bool` | `parse_bool`: `true` or `false`, in lower case |
| `String` | the text itself |

A refinement of one of these is read as its base type, and the function's own entry check holds the value to the predicate.

Text the parsing function gives an `Err` for is refused with `E909`, before the function runs. So `1_000`, `0x10` and `TRUE` are refused, and so is a decimal whose nearest `Float64` is not finite, such as `1e400`. §9.6.15 has no spelling for an infinity or a NaN, so the command line has none either.

A parameter of any other type (an `Array`, a `Tuple`, a `Map`, an `Option` or another data type, a function) has no text form here, and the call is refused with `E909`, whatever the argument. Call such a function from a `main` that builds the value.

### 12.6.3 Return Value Extraction

The raw WASM return value is extracted and returned as a Python `int` or `float`:

- `i64` results → Python `int`
- `i32` results → Python `int`
- `f64` results → Python `float`
- Void results (Unit) → `None`

### 12.6.4 Stdout and Stderr Capture

All `IO.print` calls during execution write their bytes to an in-memory buffer. The buffer contents are returned as text in `ExecuteResult.stdout`. This allows programmatic inspection of output without interfering with the host process's stdout. `execute(tee_stdout=True)` also mirrors each write live to the host's stdout as it happens.

A captured text is one reading of the captured bytes, made when the caller asks for it: their UTF-8 decoding, in which a byte that is not part of a well-formed sequence would read as U+FFFD. A `String` holds no such byte, so the text is the program's strings, end to end. `ExecuteResult`, a trap's kept output, the `--json` envelope and the browser's `getStdout()` and `getStderr()` all give that reading.

A stream receives the bytes themselves. A Python text stream is flushed and the bytes are written to the binary layer beneath it, so neither its encoding nor its newline rule applies to them, and they keep their place among text written to the same stream. A text-only stream, one with no binary layer or one that is not an `io.TextIOBase`, is handed the text instead, and its own rules decide what it does with it.

`IO.stderr` has a parallel capture path, which is opt-in. By default, `IO.stderr` writes go directly to the host's `sys.stderr` (Python) or equivalent browser sink. Callers that want to capture stderr for inspection pass `execute(capture_stderr=True)`, which routes writes into an in-memory buffer exposed as `ExecuteResult.stderr`. When the flag is `False` (the default), `ExecuteResult.stderr` is an empty string.

`vera run` calls `execute(capture_stderr=True, tee_stdout=True)`. `IO.print` output streams to the terminal as the program writes it, and the CLI ends it with a newline if the last write lacked one. The function's return value is printed only when the program printed nothing: a function that prints `hello` and returns `42` shows `hello` alone, one that only returns `42` shows `42`, and a `Unit` result prints nothing. `IO.stderr` output is captured and its bytes are written to stderr once the call returns, ending with a newline if it lacked one. The closing newline and the printed return value are written as bytes too, so on success the standard output of `vera run` is the same bytes on every platform, each newline a `\n`. `vera run --json` turns off the live mirror and always reports both the return value and the output, as `value` and `stdout`; it adds `stderr` when the program wrote any.

## 12.7 Error Handling

### 12.7.1 WASM Traps

WASM traps are unrecoverable runtime errors. The following conditions cause traps:

| Condition | WASM Instruction | Source | Kind |
|-----------|-----------------|--------|------|
| Integer division by zero | `i64.div_s`, `i64.rem_s` | `/` or `%` on `Int` or `Nat` | `divide_by_zero` |
| Integer overflow (in `i64.div_s`) | `i64.div_s` | `Int.min_value / -1` | `overflow` |
| Float-to-integer truncation of NaN, an infinity or a value past its range | `i64.trunc_f64_s`, etc. | None in a compiled program: every conversion is checked before it truncates (Chapter 11, Section 11.8.5), and `float_to_string` truncates nothing (Chapter 9, Section 9.6.11) | `float_conversion` |
| A failed runtime check | `unreachable`, after a `vera.contract_fail` or `vera.trap` call | A contract (a built-in's declared precondition included), arithmetic overflow (`abs(-2^63)` included), a `@Nat` narrowing, `@Nat` subtraction, an `assert`, an array or `string_char_code` index, a `Float64` to `Int` conversion, heap exhaustion, an exception leaving an entry point (Chapter 11, Section 11.8.5) | The kind the call names (Sections 12.4.3, 12.4.6) |
| An exception leaving an export no boundary wraps | `throw` | A module not compiled from Vera; every Vera entry point declaring `Exn<T>` has a boundary | `uncaught_exception` |
| The end of a program that called `IO.exit` | `unreachable`, after a `vera.exit` call | `IO.exit` | None: the host reports the exit code (Section 12.4.1.6) |
| A runtime-internal stop | `unreachable`, with no call before it | A WASI host I/O failure, or a runtime tripwire (the shadow stack's chain ending before the chunk `$gc_sp` is in, which no push builds) | `unreachable` |
| Out-of-bounds memory access | `i64.load`, etc. | Invalid pointer dereference by a runtime helper | `out_of_bounds` |
| Call stack exhaustion | (none) | Recursion deeper than the engine's stack | `stack_exhausted` |

When a trap occurs, the wasmtime engine raises a `WasmtimeError` or `Trap` exception. The CLI reports this as a runtime error and exits with a non-zero status.  The report names the trap by its kind (the kind a signal stored, or, for an instruction that trapped by itself, the kind its trap message identifies), with a message and the kind's Fix paragraph, the same on the browser runtime and under WASI 0.2 (Chapter 11, Section 11.8.5).  No check on a value the program computed reaches the generic `unreachable` kind.

### 12.7.2 Runtime Contract Violations

Every non-trivial contract that code generation can express is compiled as a runtime assertion, whatever the verifier's tier (Section 11.8). A failed runtime precondition or postcondition reports the contract through `vera.contract_fail` and executes `unreachable`, causing a WASM trap.

For the contract insertion strategy, see Chapter 11, Section 11.8.

The `assert` expression also compiles to a conditional trap: if the condition is false, the program traps as `assertion_failed`, with the assertion's own text (see Chapter 11, Section 11.14).

### 12.7.3 Array Bounds Checking

Array index expressions are bounds-checked at runtime. If the index is negative or greater than or equal to the array length, the program traps as `index_out_of_bounds`, with a message naming the access and its bound.  The check reads the full 64-bit index, before it is narrowed for the address arithmetic, so no index wraps into range.

For the bounds checking implementation, see Chapter 11, Section 11.12.

### 12.7.4 Host Import Failures

A host computes no built-in function, so a host can fail only in an effect operation. An operation whose result type has a failure value, `Result<T, String>`, returns `Err` for the failures its own section states (Chapter 9, Section 9.5). An operation whose signature is total, with no failure value, has nothing to return in its place: a failure of its host on an input stops the program with a `host_error`.

A trap of the module itself (an allocation that finds no memory, Section 12.7.1) and an internal invariant of the runtime stop the program too. An invariant is the runtime's own state, not the input: an export the host reads that the module lacks, a host handle that names nothing in the host's table, or a range of the module's memory the host cannot read. It stops the program with a `host_error` naming it, or, for a range of memory, as `out_of_bounds`, on every runtime.

## 12.8 Limitations

<!-- render_lists:begin limitations -->
| Limitation | Issue |
|-----------|-------|
| Browser runtime: `IO.sleep` busy-waits on the main thread (freezing the tab for the sleep duration), because the implementation uses `performance.now()` polling rather than yielding to the event loop.  Documented in §12.9.3.  Fix path: implement against the WebAssembly JavaScript Promise Integration (JSPI) proposal so the WASM call suspends on a `setTimeout` continuation; Asyncify is the fallback for browsers without JSPI. Browser runtime: ANSI escape sequences are not interpreted, so `IO.print("\u{1B}[2J\u{1B}[H")` appears as literal control bytes in the DOM rather than clearing the screen and homing the cursor.  Fix path: a small ANSI-subset interpreter (~200 lines of JS) maintaining a virtual screen buffer, applied against a target `<pre>` element. | [#603](https://github.com/aallan/vera/issues/603) |
<!-- render_lists:end limitations -->

## 12.9 Browser Runtime

The browser runtime (`vera/browser/runtime.mjs`) is a self-contained JavaScript module that provides host function implementations for running compiled Vera WASM modules in the browser or Node.js. It is an alternative to the Python/wasmtime reference runtime described in Section 12.3.

### 12.9.1 Architecture

The runtime uses **dynamic import introspection** to work with any compiled Vera program. At initialisation, it calls `WebAssembly.Module.imports(module)` to discover which host functions the module requires, then builds the import object containing only those bindings. This means the same runtime file works with every compiled Vera program, from a hello-world (1 import: `print`) to a markdown-heavy program (15+ imports).

![Dynamic import introspection: the browser runtime asks the compiled module which host functions it needs via WebAssembly.Module.imports, builds an import object with only those bindings, and instantiates: one runtime file for every program, with each State cell held in a global of the module itself.](../assets/diagrams/browser-bindings.svg)

A `State<T>` cell needs no binding, since it is the module's own global (Section 12.4.2).

### 12.9.2 Public API

```javascript
import init, { call, getStdout, getStderr } from './runtime.mjs';

// Initialize with a WASM module (URL or ArrayBuffer)
await init('module.wasm');

// Call exported functions
call('main');

// Retrieve captured output
const stdout = getStdout();
const stderr = getStderr();  // IO.stderr writes (#463)
```

The `init()` function follows the **init-then-use pattern**: async initialisation, synchronous calls after. The module is cached: calling `init()` again with the same URL is a no-op.

A WASM trap leaves `call()` as a thrown `VeraTrap`: an `Error` whose message is the trap's, carrying `kind` and `fix` beside it, named from the same kind table as the reference runtime (Section 12.7.1).  So does everything else that leaves it: an escaping `WebAssembly.Exception` as `uncaught_exception`, and an error a host binding throws as `host_error` with the binding's own message, as on the reference runtime.

### 12.9.3 IO Adaptations

The browser runtime provides browser-appropriate implementations of IO operations:

| Operation | Browser Behaviour | Reference (Python) Behaviour |
|-----------|-------------------|------------------------------|
| `IO.print` | Appends the bytes to an internal buffer, read as text by `getStdout()` | Appends the bytes to the stdout capture buffer |
| `IO.read_stdin_byte` (and `IO.read_line`, which the module defines over it) | The next byte of the given input (`stdin` lines, each followed by `\n`, or raw bytes); when none was given, `prompt()` reads a line, sent as its UTF-8 bytes and a `\n`, and a cancelled prompt is the end of input | The next byte of the `stdin` parameter or of the process's standard input, one `os.read` of one byte, or on a Windows console one read of one byte through CPython's console reader |
| `IO.read_key_byte` (and `IO.read_char`) | The next byte of the given input, `Err("EOF")` once it is spent; with no input given, returns `Result.Err`, since reading a key needs JSPI suspend/resume and the browser runtime does not implement it | Unix TTY: cbreak entered with `TCSANOW`, one `os.read` of one byte, the mode restored in a `finally`. cbreak, not raw, so `ISIG` stays on and Ctrl-C still raises `SIGINT` (exit 130) instead of arriving as a byte; Ctrl-D (`\x04`) reaches the read as a literal in cbreak and is the end of input. Windows console: `msvcrt.getwch()`, the key's UTF-8 bytes returned one per call, its other bytes held until they are. Redirected or piped stdin (either platform): one byte, where a `\x04` in the stream is an ordinary byte and only an empty read is the end of input |
| `IO.read_bytes`, `IO.write_bytes` | Return `Result.Err("File I/O not available in browser")`, and so do `IO.read_file` and `IO.write_file`, which the module defines over them | Read and write the filesystem |
| `IO.args` | Returns configurable array (default empty) | Returns CLI arguments |
| `IO.exit` | Records the exit code, read with `getExitCode()`; `call()` returns `undefined` | Records the exit code, reported as `ExecuteResult.exit_code` |
| `IO.get_env` | Returns `Option.None` (configurable map) | Reads from `os.environ` |
| `IO.sleep` | Busy-waits on `performance.now()` (main-thread blocking) | `time.sleep`, in steps |
| `IO.time` | `Date.now()` as BigInt | `int(time.time() * 1000)` |
| `IO.stderr` | Appends the bytes to an internal buffer, read as text by `getStderr()` | Writes the bytes to standard error or to the capture buffer |
| `async(Http.get/post(...))` (#841) | Eager: the request fires synchronously (XHR) at the `async(...)` point; `await` returns the buffered outcome | Concurrent: the request runs on a host worker thread; `await` blocks for it |
| `vera serve` / `<HttpServer>` handlers (#305) | Not available: the browser runtime does not host an HTTP accept loop | `vera serve` drives the accept loop with instance-per-request isolation |
| `Inference.complete` (§9.5.5) | Returns an explanatory `Result.Err` from every call: an API key in client-side JavaScript is readable from page source and network traffic; reach a provider through a server-side endpoint called with `Http` | Calls the configured provider over HTTPS |
| `DB.query` / `DB.execute` (§9.5.7) | Returns an explanatory `Result.Err` from every operation, the same credential-exposure boundary as `Inference` | Executes SQL against the database `VERA_DB_URL` selects |

The rows above fall into three kinds, and the distinction matters when reading a browser `Err`:

- **Adaptations.** `IO.print`, `IO.read_stdin_byte`, `IO.args`, `IO.exit`, `IO.get_env`, `IO.sleep`, `IO.time` and `IO.stderr` do the same job against a different substrate. The operation succeeds; only the mechanism differs. `async(Http.get/post(...))` is an adaptation of evaluation order rather than of mechanism; the values are identical, as the paragraph below says.
- **Deliberate boundaries.** `IO.read_file` / `IO.write_file` (no filesystem), `<HttpServer>` (no accept loop), and `Inference.complete` / `DB.query` / `DB.execute` (the credential would be readable from page source and network traffic) return `Err` on every call **by definition of the browser target**, not pending a fix. Reach a filesystem, a database or a model provider through a server-side endpoint and call it with `Http`, which does run in the browser.
- **Not implemented.** `IO.read_key_byte` with no input given is the only row of this kind: reading a key needs JSPI suspend/resume, which the browser runtime does not implement, so its `Err` is a stub, and unlike a boundary's it is not part of the browser target's definition.

Across the surface the two runtimes share (State, contracts, JSON, Markdown and the rest of the non-IO operations), results are identical. The boundary rows are outside that claim by construction, having no browser counterpart to agree with, and an `Http` call's outcome is host-specific for a milder reason: the browser issues it through synchronous `XMLHttpRequest`, so a JavaScript host without one returns an explanatory `Err` where the reference runtime performs the request.

`json_parse` and `json_stringify` are identical by construction: they are the standard library's Vera code, compiled into the module (§9.7.1), so no host holds JSON code of its own, and so are the five Markdown functions (§9.7.3), the library's `markdown` file. So are the logarithms and the trigonometric functions (§9.6.10): no host holds maths code, and a result's bits are the same on every host but for the sign and payload of a `NaN`, which WebAssembly leaves to the engine. `md_render` also carries a canonical form the specification states: it emits the canonical Markdown §9.7.3 describes (soft line breaks collapsed, each container's prefix re-applied to every line of every child, children separated, code spans and code blocks fenced wider than their content, a cell's `|` escaped), which is what makes the render a fixed point, but for the two shapes §9.7.3 names. The shapes §9.7.3 puts outside the round-trip property are lost identically on every runtime, running the same code.

§9.7.3 pins `md_parse`'s ADT and also its *grammar*: the character classes it is written in, the order the block constructs claim a line, the width a continuation loses, and the maximal-run rule for inline text. Without the grammar a paragraph's plain-text runs could be grouped any way (invisible to `md_render`, since the runs concatenate to the same text), and so could a delimiter run's scan, the indentation a list continuation loses, and the block markers recognised. The implementation is not the specification, so it is held to it: a `+` bullet, an `n)` ordered marker, a loose list, a list nested three deep, a thematic break needing no interior space, and a table needing a separator row are grammar decisions, not implementation accidents. A generated corpus is parsed on every runtime and each tree compared with one an oracle written from §9.7.3's text builds.

Fused async preserves the underlying value whenever the two hosts' results are comparable. Only the evaluation strategy differs, which is spec-conformant (§9.5.4 says an implementation MAY evaluate `async(e)` concurrently), and any difference that remains comes from the `Http` outcome underneath rather than from `async` itself. Mandatory parity tests enforce identical results across the shared surface.

### 12.9.4 Memory Protocol

The JavaScript runtime follows the same memory protocol as the Python runtime (Section 12.5):

- **Never cache TypedArray views** across WASM calls: `memory.buffer` can be detached by `memory.grow`. Always create fresh views before each access.
- **BigInt for i64**: JavaScript WASM i64 values are `BigInt`, not `number`. The runtime handles the conversion transparently.
- **ADT layout**: All ADT values use the same byte layout as the Python runtime (tag at offset 0, fields at computed offsets matching `codegen/registration.py`).

### 12.9.5 CLI Integration

The `vera compile --target browser` command produces a ready-to-serve directory:

```text
output_dir/
├── module.wasm          # Compiled WASM binary
├── runtime.mjs          # Self-contained JavaScript runtime
└── index.html           # Loads and runs the program
```

The `index.html` file uses an ES module script that imports from `runtime.mjs`, initialises the WASM module, calls `main()`, and displays the captured stdout in a `<pre>` element.

### 12.9.6 Parity Testing

The browser parity test suite (`tests/test_browser.py`) runs the examples the browser target can execute, and batteries over the generated `Map` and `Set` operations, through both the Python/wasmtime runtime and the Node.js/JS-runtime. The example corpus is two explicit lists in that file rather than the whole `examples/` directory, and the two carry different oracles: the examples exporting `main` are run and compared on stdout, while the ones reached as exported functions are called with fixed arguments and compared on the returned value. The batteries compare stdout. An example is excluded from the corpus when it reads stdin interactively, when it uses a host family the browser refuses (file IO, `DB`), or when it does not compile standalone, and each exclusion is recorded beside the list with its reason. This catches drift between the two implementations across the shared surface. The tests cover IO operations, State operations, contract violations, Markdown parsing/rendering, and browser bundle emission.

The four regular-expression functions, `json_parse` and `json_stringify`, the `Decimal` functions, the five Markdown functions and the five HTML functions, being the module's own code, are held to §9.6.20, §9.7.1, §9.7.2, §9.7.3 and §9.7.4 by class instruments (`tests/test_regex_in_module_1731.py`, `tests/test_json_in_module_1731.py`, `tests/test_decimal_in_module_1731.py`, `tests/test_markdown_in_module_1731.py`, `tests/test_html_in_module_1731.py`, `tests/test_html_parse_in_module_1731.py`) that run each cell natively and as a WASI component, and in Node where Node can run the harness, and compare each output with an oracle written from the specification's text. `md_render`, which carries a canonical form (§12.9.3), is checked against the oracle's rendering and also by parsing what it writes, which is the observable form of §9.7.3's round-trip property, over trees a program *built* as well as trees it parsed, since some rules are reachable only from a built one. The browser stubs are covered on two different shapes: `IO.read_file` and `IO.write_file` get per-host pinning, running both runtimes against a path that is really readable or writable so the native `Ok` and the browser `Err` are each asserted, while `IO.read_char` with no input given is checked in the browser alone (that the module links and the stub's `Err` arm is taken), with no native side to compare against.  With input given, `IO.read_line` and `IO.read_char` are compared with the reference runtime and the WASI 0.2 host byte for byte, by `tests/test_stdin_bytes_1731.py`.

Pre-commit hooks trigger parity tests on any change to the host binding surface (`vera/browser/`, `vera/codegen/api.py`). CI runs the full parity suite on every PR.
