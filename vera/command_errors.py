"""The diagnostics a command reports about its own run (#1490).

Spec §0.5.1 names two ranges that belong to no compiler phase: an ``E8xx``
code reports a program's own failure while it runs, and an ``E9xx`` code a
refusal of the command line itself, not of the program it names.  Every
command builds them here, one function per code, so each code has one
construction site and ``scripts/check_diagnostic_fields.py`` holds every one
to the fields every diagnostic carries.  A command prints the diagnostic's
``Diagnostic.format()`` as its text, and under ``--json`` the envelope
carries its ``Diagnostic.to_dict()``.

Each function takes the *description* the command words for the case in
hand (the flag, the path, the function it could not call), so the text a
command has always printed stays its description, and writes the rationale
and the fix the concept has wherever it arises.  *path* is the source file
the command was asked about, which the location names; a refusal of the
command line made before any file is read has none.
"""

from __future__ import annotations

import textwrap
from collections.abc import Mapping, Sequence
from typing import TYPE_CHECKING

from vera.errors import Diagnostic, Placed, SourceLocation, locate

if TYPE_CHECKING:
    from vera.ast import EffectRefNode, FnDecl, TypeExpr
    from vera.runtime.traps import TrapFrame


def _at(path: str | None) -> SourceLocation:
    """The location of a refusal about *path* as a whole: no position in it."""
    return locate(path, "")["location"]  # pragma: no mutate — line 0 quotes nothing, and only the location is kept


def runtime_trap(
    path: str | None,
    description: str,
    *,
    fix: str = "",
    frames: Sequence[TrapFrame] = (),
    sources: Mapping[str, str] | None = None,
) -> Diagnostic:
    """E800: the program trapped while it ran.

    *description* is the trap's message and *fix* its kind's paragraph,
    empty for the kinds whose message already says what to change.  The
    location is the first function of the program's own the backtrace
    *frames* name, at the line its declaration starts on, quoting that
    line from *sources* (each source text by the file a frame names: the
    program's and each module's it imports); or *path*, with no position,
    when the trap unwound through none (a trap in a runtime helper alone,
    or one the classifier could not read a backtrace from).
    """
    placed = locate(path, "")  # pragma: no mutate — line 0 is no position, so no line is cut from the text
    for frame in frames:
        if not frame.is_builtin and frame.line_start is not None:
            placed = locate(frame.file, (sources or {}).get(frame.file, ""),
                            frame.line_start, 1)
            break
    return Diagnostic(
        description=description,
        **placed,
        rationale=(
            "The program stopped while it ran, and nothing after that point "
            "ran: a check the compiler emitted failed, WebAssembly refused an "
            "operation, an exception escaped every handler, or a host "
            "function failed. The trap's kind is `trap_kind` in the `--json` "
            "envelope, and the source backtrace names the functions it "
            "unwound through."
        ),
        fix=fix,
        spec_ref='Chapter 0, Section 0.5.1 "Diagnostic Structure"',
        severity="error",  # pragma: no mutate — `Diagnostic`'s default severity is "error"
        error_code="E800",
    )


def file_not_found(path: str, *, description: str | None = None) -> Diagnostic:
    """E900: the command names a source file that does not exist, or names
    none that a file can be (an empty argument, a directory: *description*
    says which)."""
    return Diagnostic(
        description=description or f"file not found: {path}",
        location=_at(path),
        rationale=(
            "A command reads the Vera source file its command line names, "
            "and no file exists at that path. A relative path is read from "
            "the directory the command runs in; a directory, or an empty "
            "argument, is not a source file."
        ),
        fix=(
            "Name a .vera file that exists: a path relative to the directory "
            "the command runs in, or an absolute one.\n\n"
            "  vera check path/to/program.vera"
        ),
        spec_ref='Chapter 0, Section 0.5.1 "Diagnostic Structure"',
        severity="error",
        error_code="E900",
    )


def option_not_accepted(description: str, *, fix: str | None = None) -> Diagnostic:
    """E901: an option given to a command that does not read it.  *fix*
    replaces the general fix where the case has its own: an option written
    with ``=``, or a file whose name begins with a dash."""
    return Diagnostic(
        description=description,
        location=_at(None),
        rationale=(
            "An option belongs to the commands that read it. A command that "
            "cannot honour an option refuses it rather than ignore it, so an "
            "option never seems to take effect where it does not."
        ),
        fix=fix if fix is not None else (
            "Drop the option, or give it to the command that takes it:\n\n"
            "  vera verify --timeout-ms 60000 program.vera\n"
            "  vera test --distrust program.vera\n"
            "  vera verify --no-reconcile program.vera"
        ),
        spec_ref='Chapter 0, Section 0.5.1 "Diagnostic Structure"',
        severity="error",
        error_code="E901",
    )


def contradictory_options(
    description: str, path: str | None = None,
) -> Diagnostic:
    """E902: options that cannot hold together."""
    return Diagnostic(
        description=description,
        location=_at(path),
        rationale=(
            "The options on this command line cannot all hold: one needs "
            "another that is absent, or two ask for opposite things, so the "
            "command cannot tell which was meant."
        ),
        fix=(
            "Keep one consistent set of options, as the description says. "
            "`--world server` needs `--target wasi-p2` and is served, not "
            "run; `--fn` runs under the default target; `vera verify` takes "
            "`--reconcile` or `--no-reconcile`:\n\n"
            "  vera compile --target wasi-p2 --world server program.vera\n"
            "  vera run --fn f program.vera"
        ),
        spec_ref='Chapter 0, Section 0.5.1 "Diagnostic Structure"',
        severity="error",
        error_code="E902",
    )


def invalid_option_value(description: str) -> Diagnostic:
    """E903: an option, or the variable standing for one, with a value it
    does not take."""
    return Diagnostic(
        description=description,
        location=_at(None),
        rationale=(
            "An option's value must be one the option takes. The description "
            "names the option and, where it takes a fixed set, the values."
        ),
        fix=(
            "Give the option a value it takes, as the next argument: "
            "`--target` wasm, browser or wasi-p2 (for `vera run`, wasm or "
            "wasi-p2); `--world` cli or server; `--trials` a positive "
            "integer; `--port` an integer from 0 to 65535; `--fn` a "
            "function's name; `--timeout-ms` and VERA_Z3_TIMEOUT_MS a "
            "positive integer number of milliseconds, at most 4294967295.\n\n"
            "  vera verify --timeout-ms 60000 program.vera"
        ),
        spec_ref='Chapter 0, Section 0.5.1 "Diagnostic Structure"',
        severity="error",
        error_code="E903",
    )


def command_not_understood(
    description: str, *, fix: str | None = None,
) -> Diagnostic:
    """E904: an unknown command, a command that reads a file and names none
    or more than one, or one that reads none and names one.  *fix* replaces
    the general fix where the case has its own (`second_file_refused`)."""
    return Diagnostic(
        description=description,
        location=_at(None),
        rationale=(
            "`vera` takes a command, its options and, for a command that "
            "reads a program, the path of the program's source file. The "
            "usage text lists the commands."
        ),
        fix=fix if fix is not None else (
            "Name one of the commands the usage lists, and the file it "
            "reads:\n\n"
            "  vera check program.vera"
        ),
        spec_ref='Chapter 0, Section 0.5.1 "Diagnostic Structure"',
        severity="error",
        error_code="E904",
    )


def second_file_refused(command: str, count: int) -> Diagnostic:
    """E904: a command that reads one source file, named more than one.

    Refused rather than any one of them read: a gate that read the first
    of two files and exited 0 would pass a program nobody checked (#1872).
    Its fix says how to do what the command line meant.
    """
    return command_not_understood(
        f"`vera {command}` reads one file, and the command line names "
        f"{count}.",
        fix=(
            "Run the command once for each file, and gate on every exit "
            "code:\n\n"
            f"  for f in a.vera b.vera; do vera {command} \"$f\" || exit 1; "
            "done"
        ),
    )


def no_exports(path: str | None, description: str) -> Diagnostic:
    """E905: the compiled module exports no function to call."""
    return Diagnostic(
        description=description,
        location=_at(path),
        rationale=(
            "A module's entry points are the public functions code "
            "generation compiled. With none, the compiled module has nothing "
            "a host can call."
        ),
        fix=(
            "Declare the function to call public. Where code generation "
            "dropped a public function, fix the construct its [E602] "
            "warning names, and where one leaves a `State<T>` cell "
            "unhandled, handle the cell in its body:\n\n"
            "  public fn main(-> @Int)\n"
            "    requires(true)\n"
            "    ensures(true)\n"
            "    effects(pure)\n"
            "  {\n"
            "    0\n"
            "  }"
        ),
        spec_ref='Chapter 0, Section 0.5.1 "Diagnostic Structure"',
        severity="error",
        error_code="E905",
    )


def fn_not_exported(path: str | None, description: str) -> Diagnostic:
    """E906: ``--fn`` names a function the module does not export."""
    return Diagnostic(
        description=description,
        location=_at(path),
        rationale=(
            "`--fn` names the function to call, and only an exported one, a "
            "public function code generation compiled, can be called from "
            "outside the module."
        ),
        fix=(
            "Name a function the description lists as exported, or declare "
            "the one you meant public:\n\n"
            "  vera run program.vera --fn main"
        ),
        spec_ref='Chapter 0, Section 0.5.1 "Diagnostic Structure"',
        severity="error",
        error_code="E906",
    )


def entry_dropped(path: str | None, description: str) -> Diagnostic:
    """E907: the function to run was dropped by code generation."""
    return Diagnostic(
        description=description,
        location=_at(path),
        rationale=(
            "Code generation dropped the function to run, because its body, "
            "or the body of a function it calls, holds a construct code "
            "generation cannot compile. Running another function in its "
            "place would answer a question nobody asked."
        ),
        fix=(
            "Fix the construct the [E602] warning names (the [E620] chain "
            "says which call reaches it), or run another exported function "
            "with --fn."
        ),
        spec_ref='Chapter 0, Section 0.5.1 "Diagnostic Structure"',
        severity="error",
        error_code="E907",
    )


def unhandled_state(decl: FnDecl, placed: Placed) -> Diagnostic | None:
    """E914: *decl*'s row leaves a ``State<T>`` cell to its caller's handler,
    so nothing outside the program runs it (spec §7.5.1, #2112).  ``None``
    where the row names no ``State``.

    A row is what says which effects a function leaves unhandled, so the
    row alone is read.  The fix is `_handled_inside`, which is right whoever
    calls the function, a host that calls it by a fixed name included.  An
    instance of a generic function takes `_handled_outside`: its body is
    the generic's, which has no first value to write for every type.
    """
    from vera.ast import EffectRef, EffectSet

    if not isinstance(decl.effect, EffectSet):
        return None
    cells = [
        eff.type_args[0] for eff in decl.effect.effects
        if isinstance(eff, EffectRef) and eff.name == "State"
        and eff.type_args and len(eff.type_args) == 1]
    if not cells:
        return None
    # A clone is named for the instance it is; the source names the generic.
    name, _, instance = decl.name.partition("$")
    named = _named(cells)
    return Diagnostic(
        description=(
            f"Function '{name}' leaves {named} unhandled, so it cannot be "
            "run from outside the program."
        ),
        **placed,
        rationale=(
            "A `State<T>` cell has no default value: a handler writes its "
            "first one. A function whose effect row names `State<T>` reads "
            "and writes the cell of a handler around its call, and a call "
            "from outside the program has none, so the compiled module does "
            "not export the function."
        ),
        fix=(
            _handled_outside(decl, name, cells) if instance
            else _handled_inside(decl, name, decl.effect.effects, cells)),
        spec_ref='Chapter 12, Section 12.3.3 "Entry Point Resolution"',
        severity="error",
        error_code="E914",
    )


#: The functions a host calls by a fixed name (spec §12.3.3): `main`, and
#: the `handle` of an HTTP server, which nothing in a program can call.
_CALLED_BY_NAME = ("main", "handle")


def _named(cells: Sequence[TypeExpr]) -> str:
    from vera.ast import format_type

    return " and ".join(f"`State<{format_type(cell)}>`" for cell in cells)


def _in_handlers(cells: Sequence[TypeExpr], body: str) -> tuple[str, str]:
    """The declarations and the expression that run *body* with each of
    *cells* handled.  The first is innermost, so that a bare `get` or `put`
    in *body* is still the first one's (spec §7.4).  A handler keys its cell
    by a type name (E340), so a refinement written in place is named."""
    from vera.ast import (
        NamedType, RefinementType, format_type, state_handler_head)

    types = ""
    lines = [body]
    for index, cell in enumerate(cells):
        if isinstance(cell, RefinementType):
            alias = "Cell" + (str(index) if index else "")
            types += f"type {alias} = {format_type(cell)};\n\n"
            cell = NamedType(name=alias, type_args=None)
        text = format_type(cell)
        lines = [
            f"{state_handler_head(cell)} {{",
            f"  get(@Unit) -> {{ resume(@{text}.0) }},",
            f"  put(@{text}) -> {{ resume(()) }}",
            "} in {",
            *(f"  {line}" for line in lines),
            "}"]
    return types, "\n".join(lines)


def _handled_inside(
    decl: FnDecl, name: str, row: Sequence[EffectRefNode],
    cells: Sequence[TypeExpr],
) -> str:
    """The function itself with its cells handled in its body and out of
    its row."""
    from vera.ast import EffectRef, NewExpr, OldExpr
    from vera.fold import walk
    from vera.formatter import format_effect_ref_structural

    kept = [
        format_effect_ref_structural(eff) for eff in row
        if not (isinstance(eff, EffectRef) and eff.name == "State")]
    left = f"<{', '.join(kept)}>" if kept else "pure"
    types, handled = _in_handlers(cells, "<the body as it is>")
    code = (f"{types}public fn {name}(...)\n  ...\n  effects({left})\n{{\n"
            + textwrap.indent(handled, "  ") + "\n}")
    fix = (
        f"Give the cell its first value inside '{name}': put the body in a "
        f"handler, and take {_named(cells)} out of the effect row:\n\n"
        + textwrap.indent(code, "  "))
    if any(isinstance(node, (OldExpr, NewExpr))
           for node in walk(tuple(decl.contracts))):
        fix += (
            "\n\nThe function's contract reads the cell with `old` or `new`, "
            "and has no cell to read once the body handles it: say what the "
            "clause says of the result instead, or take the clause out.")
    if name not in _CALLED_BY_NAME:
        fix += (
            "\n\nWhere another function calls this one under a handler, or "
            "it calls itself, each call would then start a cell of its own. "
            "Leave it as it is there, and run a public function that calls "
            "it inside the handler.")
    return fix


def _handled_outside(
    decl: FnDecl, name: str, cells: Sequence[TypeExpr],
) -> str:
    """A call of the function inside a handler of its cells."""
    from vera.ast import format_type

    shown = [format_type(p) for p in decl.params]
    args = "" if not shown else "()" if shown == ["Unit"] else "..."
    types, handled = _in_handlers(cells, f"{name}({args})")
    return (
        "Call it inside a handler that gives the cell its first value, "
        "in a public function that is not generic and whose row does not "
        "name `State`, and run that function:\n\n"
        + textwrap.indent(types + handled, "  "))


def target_requirement(path: str | None, description: str) -> Diagnostic:
    """E908: the program lacks what its target, or ``vera serve``, needs."""
    return Diagnostic(
        description=description,
        location=_at(path),
        rationale=(
            "A target needs something of the program: `--target browser` "
            "calls `main` when the page loads, `--target wasi-p2` hosts only "
            "the host families it implements, and `vera serve` calls "
            "`handle(@Request -> @Response)` for each request."
        ),
        fix=(
            "Give the program what the target needs, as the description "
            "says, or build it for the default target:\n\n"
            "  vera run program.vera"
        ),
        spec_ref='Chapter 0, Section 0.5.1 "Diagnostic Structure"',
        severity="error",
        error_code="E908",
    )


def takes_never(
    decl: FnDecl, param: TypeExpr, placed: Placed,
) -> Diagnostic:
    """E909 for *decl*, a function whose parameter *param* is a `Never`, so
    that no host can call it whatever it passes (#1909)."""
    from vera.ast import format_type

    name = decl.name.partition("$")[0]
    return arguments_do_not_fit(
        None,
        f"Function '{name}' takes a parameter of type "
        f"`{format_type(param)}`, which has no value, so it cannot be run "
        "from outside the program.",
        uncallable=placed)


def arguments_do_not_fit(
    path: str | None, description: str, *, no_text: bool = False,
    uncallable: Placed | None = None,
) -> Diagnostic:
    """E909: the arguments ``vera run`` was given do not fit the function.

    *no_text* is for a parameter whose type no argument can write, and
    *uncallable* the place of a function that no argument fits."""
    fix = (
        "Pass the arguments the function takes, one for each parameter that "
        "holds a value (a `Unit` parameter takes none), each a value of its "
        "type:\n\n"
        "  vera run program.vera --fn f -- 1 2"
    )
    if no_text:
        fix = (
            "Write a `main` that builds the value and calls the function, "
            "and run that:\n\n"
            "  vera run program.vera"
        )
    rationale = (
        "`vera run` passes the arguments after `--` to the function it "
        "calls, one for each parameter that holds a value (a `Unit` "
        "parameter takes none), each read as its parameter's type and "
        "held to that type's range."
    )
    if uncallable is not None:
        fix = (
            "Declare the parameter at a type that has a value, or remove "
            "it.")
        rationale = (
            "`Never` has no values, so nothing outside the program has an "
            "argument to give. Inside it, an expression that never returns "
            "can stand there, and the call is not reached. The compiled "
            "module declares no such parameter and does not export the "
            "function."
        )
    placed = uncallable or locate(path, "")
    return Diagnostic(
        description=description,
        **placed,
        rationale=rationale,
        fix=fix,
        spec_ref='Chapter 0, Section 0.5.1 "Diagnostic Structure"',
        severity="error",
        error_code="E909",
    )


def cannot_bind(description: str, path: str | None = None) -> Diagnostic:
    """E910: ``vera serve`` cannot bind the address it was given."""
    return Diagnostic(
        description=description,
        location=_at(path),
        rationale=(
            "`vera serve` listens on a host and port, and the operating "
            "system refused to bind them: another process holds the port, or "
            "the host names no interface of this machine."
        ),
        fix=(
            "Serve on a free port, or stop the process that holds this "
            "one:\n\n"
            "  vera serve --port 8080 program.vera"
        ),
        spec_ref='Chapter 0, Section 0.5.1 "Diagnostic Structure"',
        severity="error",
        error_code="E910",
    )


def output_not_writable(
    path: str | None, output: str, error: OSError,
) -> Diagnostic:
    """E912: the command cannot write the output it was asked to, *output*:
    its directory does not exist, or the command may not write there."""
    return Diagnostic(
        description=(
            f"cannot write the output {output}: {error.strerror or error}"),
        location=_at(path),
        rationale=(
            "The command writes its output to the path its command line "
            "names, or beside the source, and the operating system refused "
            "the write: the path's directory does not exist, the path is a "
            "directory, or the command may not write there."
        ),
        fix=(
            "Name an output path in a directory that exists and the command "
            "may write, or create the directory first:\n\n"
            "  vera compile -o build/program.wasm program.vera"
        ),
        spec_ref='Chapter 0, Section 0.5.1 "Diagnostic Structure"',
        severity="error",
        error_code="E912",
    )


def source_unreadable(path: str, error: OSError) -> Diagnostic:
    """E913: the command cannot read the source file it names, and the
    operating system's error does not say that no file is there (#1919):
    the process may not read the file, or may not enter a directory on its
    path.  A missing file is E900."""
    return Diagnostic(
        description=(
            f"cannot read the source file {path}: {error.strerror or error}"),
        location=_at(path),
        rationale=(
            "A command reads the Vera source file its command line names, "
            "and the operating system refused to read it or to say whether "
            "it is there: the process that runs the command may not read the "
            "file, or may not enter a directory on its path. The file may "
            "exist; the command cannot tell."
        ),
        fix=(
            "Let the process read the file and enter each directory on its "
            "path, or name a copy of the file it can read. On a POSIX "
            "system:\n\n"
            "  chmod 755 path/to\n"
            "  chmod 644 path/to/program.vera\n"
            "  vera check path/to/program.vera"
        ),
        spec_ref='Chapter 0, Section 0.5.1 "Diagnostic Structure"',
        severity="error",
        error_code="E913",
    )


def optional_dependency(description: str) -> Diagnostic:
    """E911: a command needs an optional extra that is not installed."""
    return Diagnostic(
        description=description,
        location=_at(None),
        rationale=(
            "The language server's transport is an optional extra, so the "
            "base install stays minimal, and `vera lsp` needs it."
        ),
        fix=(
            "Install the extra in the source checkout:\n\n"
            '  pip install -e ".[lsp]"'
        ),
        spec_ref='Chapter 0, Section 0.5.1 "Diagnostic Structure"',
        severity="error",
        error_code="E911",
    )
