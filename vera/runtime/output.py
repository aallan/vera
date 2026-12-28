"""How a program's output reaches a stream: as its bytes (#1731).

``IO.print`` and ``IO.stderr`` write the bytes their String holds (spec
§9.5.1), and the module holds those bytes.  A Python standard stream is two
layers: a text layer, whose encoding and newline rule choose the bytes for
the text it is handed (on Windows ``\\r\\n`` for each ``\\n``), over a binary
layer, which writes what it is given.  A program's output goes to the binary
layer.  Every path that puts a program's output on a stream goes through
this module: the live mirror and the live stderr of ``execute()`` and of the
WASI runner, the CLI's replay, and ``vera serve``'s console.

What *text* the captured bytes make, for a caller that reads them, is
:func:`vera.runtime.text.safe_utf8_decode`'s to say.
"""

from __future__ import annotations

import io
from collections.abc import Callable
from typing import Any, TextIO

from vera.runtime.text import safe_utf8_decode, whole_characters


def _binary_layer(stream: TextIO) -> Any:
    """The binary layer beneath *stream*, or None for a text-only stream.

    Only an ``io.TextIOBase`` is asked: a wrapper that is not one and has a
    ``buffer`` has usually borrowed it from the stream it wraps
    (``__getattr__``), and writing there would pass the wrapper by.
    """
    if isinstance(stream, io.TextIOBase):
        return getattr(stream, "buffer", None)
    return None


def _write_all(binary: Any, data: bytes) -> None:
    """Write every byte of *data*: a raw layer, which a stream has under
    ``python -u``, may take part of it and say how much.  A count that is
    not of the bytes it was given is an error, since nothing says which of
    them it wrote."""
    rest = memoryview(data)
    while rest:
        taken = binary.write(rest)
        if not isinstance(binary, io.RawIOBase):
            return
        if taken is None:
            raise BlockingIOError("the output stream would block")
        if not 1 <= taken <= len(rest):
            raise OSError(f"the output stream says it took {taken} of the "
                          f"{len(rest)} bytes it was given")
        rest = rest[taken:]


def write_output(stream: TextIO, data: bytes) -> None:
    """Write a program's output *data* to *stream* and flush it.

    The bytes go to the stream's binary layer unchanged, after the text
    layer is flushed, so they follow whatever text was written before them.
    A text-only stream (an ``io.StringIO``, a notebook's stdout, a wrapper
    that is no ``io.TextIOBase``) is handed the text ``safe_utf8_decode``
    makes of them, and its own rules decide what becomes of that.
    """
    binary = _binary_layer(stream)
    if binary is None:
        stream.write(safe_utf8_decode(data))
    else:
        stream.flush()
        _write_all(binary, data)
    stream.flush()


class LiveOutput:
    """A stream a program's output is mirrored to as it is written.

    *stream* is asked for at each write, so ``sys.stdout`` is whatever it is
    then.  A write may end inside a character (the WASI adapter writes at
    most 4096 bytes at a time), and a stream may read each write by itself,
    so the stream is handed a character once its last byte arrives, whichever
    layer it is written to.  The runner that makes one calls :meth:`finish`
    when the run ends, however it ends.
    """

    def __init__(self, stream: Callable[[], TextIO]) -> None:
        self._stream = stream
        self._held = b""  # the first bytes of a character, its last to come

    def write(self, data: bytes) -> None:
        data = self._held + data
        whole = whole_characters(data)
        self._held = data[whole:]
        write_output(self._stream(), data[:whole])

    def finish(self) -> None:
        """Hand over what is held, as it is: no more of it will come."""
        held, self._held = self._held, b""
        if held:
            write_output(self._stream(), held)
