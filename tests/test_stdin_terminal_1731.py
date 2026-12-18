"""`IO.read_char` and `IO.read_line` on a real terminal (#1731).

The module reads standard input one byte a call: `IO.read_char` through
`IO.read_key_byte`, which on a Unix terminal reads in cbreak mode (no
Enter, no echo, Ctrl-C still a signal), and `IO.read_line` through
`IO.read_stdin_byte`, which reads the terminal as it is, a cooked line.
Each test runs `vera run` on the slave side of a pseudo-terminal and types
on the master side, as a user at a terminal does.  The standard library's
`pty` needs POSIX terminals; where it cannot be imported the tests skip.

A test types only once the terminal is in the mode it is about, and never
after a sleep.  A key is typed once the terminal has left canonical mode,
which the host does only around a key's read: a key typed earlier passes
through the cooked line discipline, where Ctrl-D at the start of a line is
an end-of-file mark that Linux hands back as a NUL byte once canonical
mode is switched off (macOS hands back the 0x04).  A cooked line is typed
once the program has printed the marker it prints just before its read,
with the terminal still canonical: nothing between the two changes the
terminal's mode, so the line discipline holds the line the same whether
it arrives before the read or during it.
"""

from __future__ import annotations

import os
import select
import sys
import time
from pathlib import Path

import pytest

pty = pytest.importorskip("pty", reason="no POSIX pseudo-terminals here")
termios = pytest.importorskip("termios", reason="no POSIX terminal modes here")

ROOT = Path(__file__).resolve().parent.parent

#: A guard against a hang, not a time limit.
_PATIENCE = 120.0

_IO_MAIN = """\
public fn main(@Unit -> @Unit)
  requires(true)
  ensures(true)
  effects(<IO>)
{
"""

_SHOW = """\
private fn shown(@Result<String, String> -> @String)
  requires(true)
  ensures(true)
  effects(pure)
{
  match @Result<String, String>.0 {
    Ok(@String) -> string_concat(string_concat("[", @String.0), "]"),
    Err(@String) -> string_concat(string_concat("<", @String.0), ">")
  }
}

"""

#: Three keys, each printed as it is read.
_THREE_KEYS = _SHOW + _IO_MAIN + """\
  IO.print(shown(IO.read_char(())));
  IO.print(shown(IO.read_char(())));
  IO.print(shown(IO.read_char(())));
  IO.print("|done")
}
"""

#: The marker a program prints just before a cooked read.
_READY = b"|ready"

#: One line.
_ONE_LINE = _SHOW + _IO_MAIN + """\
  IO.print("|ready");
  IO.print(shown(IO.read_line(())));
  IO.print("|done")
}
"""

#: A key, then a trap.
_KEY_THEN_TRAP = _SHOW + _IO_MAIN + """\
  IO.print(shown(IO.read_char(())));
  let @Int = 0;
  let @Int = 10 / @Int.0;
  IO.print("after")
}
"""

#: Runs `vera run` on the program its argument names, in this process, and
#: then prints the terminal's ICANON and ECHO bits as `vera run` left them.
_WRAPPER = """\
import sys
import termios
from vera.cli import main

sys.argv = ["vera", "run", sys.argv[1]]
code = 0
try:
    main()
except SystemExit as stop:
    code = stop.code
lflag = termios.tcgetattr(0)[3]
print("|mode icanon=%d echo=%d exit=%s" % (
    bool(lflag & termios.ICANON), bool(lflag & termios.ECHO), code))
"""


class Terminal:
    """`vera run` of a program on the slave side of a pseudo-terminal."""

    def __init__(self, directory: Path, source: str, *, wrapped: bool = False) -> None:
        program = directory / "program.vera"
        program.write_text(source, encoding="utf-8")
        if wrapped:
            wrapper = directory / "wrapper.py"
            wrapper.write_text(_WRAPPER, encoding="utf-8")
            argv = [sys.executable, str(wrapper), str(program)]
        else:
            argv = [sys.executable, "-m", "vera.cli", "run", str(program)]
        env = dict(os.environ, PYTHONPATH=str(ROOT))
        self.pid, self.master = pty.fork()
        if self.pid == 0:  # pragma: no cover — the child
            os.execve(argv[0], argv, env)
        self.seen = b""
        self.closed = False
        # The mode is read through the master, which reports the slave's
        # (Linux's TCGETS on a pty master reads its linked slave).  A new
        # terminal is canonical, so a master that reported its own mode
        # instead would fail here rather than let a key be typed early.
        assert self.canonical(), "the master does not report the slave's mode"

    def canonical(self) -> bool:
        """Whether the terminal is in canonical (cooked) mode now."""
        return bool(termios.tcgetattr(self.master)[3] & termios.ICANON)

    def _drain(self, wait: float) -> None:
        """Add what the terminal shows within *wait* seconds to `seen`."""
        if self.closed:
            time.sleep(wait)
            return
        ready, _, _ = select.select([self.master], [], [], wait)
        if not ready:
            return
        try:
            chunk = os.read(self.master, 4096)
        except OSError:  # the child closed the terminal
            chunk = b""
        if not chunk:
            self.closed = True
        self.seen += chunk

    def type_key(self, data: bytes) -> None:
        """Type *data* once the program is reading a key: the terminal has
        left canonical mode, which the host does only around a key's read.
        A key's bytes after the first arrive while that read holds cbreak."""
        deadline = time.monotonic() + _PATIENCE
        while self.canonical():
            assert not self.closed, ("the run ended before its read", self.seen)
            assert time.monotonic() < deadline, ("never left canonical mode", self.seen)
            self._drain(0.01)
        os.write(self.master, data)

    def type_line(self, data: bytes) -> None:
        """Type *data* once the program has reached its cooked read: it has
        printed the marker it prints just before the read, and the terminal
        is canonical."""
        self.wait_for(_READY)
        assert self.canonical(), self.seen
        os.write(self.master, data)

    def wait_for(self, needle: bytes) -> bytes:
        """Read the terminal until *needle* appears; what it showed."""
        deadline = time.monotonic() + _PATIENCE
        while needle not in self.seen and not self.closed:
            assert time.monotonic() < deadline, (needle, self.seen)
            self._drain(0.2)
        assert needle in self.seen, (needle, self.seen)
        return self.seen

    def close(self) -> int:
        """Wait for the child; its exit status."""
        deadline = time.monotonic() + _PATIENCE
        while True:
            pid, status = os.waitpid(self.pid, os.WNOHANG)
            if pid:
                break
            if time.monotonic() > deadline:
                os.kill(self.pid, 9)
                os.waitpid(self.pid, 0)
                raise AssertionError(("the run did not end", self.seen))
            self._drain(0.05)
        os.close(self.master)
        return os.waitstatus_to_exitcode(status)


@pytest.fixture
def terminal(tmp_path: Path):  # type: ignore[no-untyped-def]
    opened: list[Terminal] = []

    def start(source: str, *, wrapped: bool = False) -> Terminal:
        opened.append(Terminal(tmp_path, source, wrapped=wrapped))
        return opened[-1]

    yield start
    for each in opened:
        try:
            os.kill(each.pid, 9)
            os.waitpid(each.pid, 0)
        except (ProcessLookupError, ChildProcessError):
            pass


def test_a_key_is_read_with_no_enter_and_whole(terminal) -> None:  # type: ignore[no-untyped-def]
    """Each key is read when it is typed, with no Enter, and a two-, three-
    or four-byte character typed as one key comes back whole: the bytes
    after the first survive the terminal leaving cbreak mode and entering
    it again between one byte's read and the next."""
    run = terminal(_THREE_KEYS)
    for key in ("é", "€", "\U0001f600"):
        run.type_key(key.encode())
        run.wait_for(f"[{key}]".encode())
    run.wait_for(b"|done")
    assert run.close() == 0
    # cbreak reads with no echo: each key appears once, in its brackets.
    assert run.seen.count("\U0001f600".encode()) == 1


def test_ctrl_d_at_the_start_of_a_cooked_line_is_end_of_input(terminal) -> None:  # type: ignore[no-untyped-def]
    """`IO.read_line` reads the terminal as it is, a cooked line, where
    Ctrl-D at the start of a line ends the input: `Err("EOF")`."""
    run = terminal(_ONE_LINE)
    run.type_line(b"\x04")
    run.wait_for(b"<EOF>|done")
    assert run.close() == 0


def test_a_cooked_line_is_read_up_to_enter(terminal) -> None:  # type: ignore[no-untyped-def]
    """A line typed at the terminal is the line, without its newline (the
    terminal hands over `\\n` for Enter)."""
    run = terminal(_ONE_LINE)
    run.type_line(b"h\xc3\xa9llo\r")
    run.wait_for("[héllo]|done".encode())
    assert run.close() == 0


def test_ctrl_d_as_a_key_is_end_of_input(terminal) -> None:  # type: ignore[no-untyped-def]
    """In cbreak mode Ctrl-D arrives as a byte, which `IO.read_key_byte` on
    a terminal reports as end of input, as the cooked line would."""
    run = terminal(_THREE_KEYS)
    for key, shown in ((b"\x04", b"<EOF>"), (b"a", b"[a]"), (b"b", b"[b]")):
        run.type_key(key)
        run.wait_for(shown)
    run.wait_for(b"|done")
    assert run.close() == 0
    assert b"<EOF>[a][b]|done" in run.seen, run.seen


def test_the_terminal_s_mode_is_restored_after_a_trap(terminal) -> None:  # type: ignore[no-untyped-def]
    """A program that reads a key and then traps leaves the terminal in the
    mode it found it in: canonical, with echo."""
    run = terminal(_KEY_THEN_TRAP, wrapped=True)
    run.type_key(b"k")
    shown = run.wait_for(b"|mode")
    run.wait_for(b"exit=")
    run.close()
    assert b"[k]" in shown
    assert b"|mode icanon=1 echo=1 exit=1" in run.seen, run.seen
