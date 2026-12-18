"""Every built-in name follows spec §9.1.1 (#509).

The class: a registered built-in whose name breaks the naming rule.  This
file reads the registry `vera builtins --json` prints
(`vera.introspect.builtins_payload`) and holds every name in it to the
rule, as spec §9.1.1 states it:

- a name with a `to` word is `source_to_target`, each side one of the
  domains rule 6 lists;
- a name with an `is` word is `domain_is_predicate`;
- every other name starts with a domain rule 6 lists, or is one of the
  prefix-less names rule 4 lists, the parsers rule 8 lists or the `Async`
  functions rule 9 lists.

The four lists are read from the spec itself, between the
`builtin-names:domains`, `builtin-names:prefix-less`,
`builtin-names:parsers` and `builtin-names:async` markers, so the spec is
the one place they are written.  A new parser or a third `Async` function
fails here until the spec names it.

The names this change removed, with no alias, are `REMOVED`, the one
list of them: the refusal tests in `test_string_classifiers_509.py` read
it, and so does the scan at the end of this file, which holds every
tracked file outside the records of history to naming none of them.
"""

from __future__ import annotations

import re
import subprocess
from pathlib import Path

import pytest

from vera.introspect import builtins_payload

pytestmark = pytest.mark.matrix(decides=[
    "vera/builtins.py",
    "vera/prelude.py",
])

ROOT = Path(__file__).resolve().parent.parent
SPEC = ROOT / "spec" / "09-standard-library.md"


def _spec_list(marker: str) -> frozenset[str]:
    """The backticked names between the spec's `<!-- marker -->` and
    `<!-- /marker -->`."""
    text = SPEC.read_text(encoding="utf-8")
    found = re.search(
        rf"<!-- {re.escape(marker)} -->(.*?)<!-- /{re.escape(marker)} -->",
        text, re.S)
    assert found is not None, f"spec §9.1.1 has no {marker} list"
    return frozenset(re.findall(r"`([a-z0-9_]+)`", found.group(1)))


#: The built-in names #509 removed, with no alias.
REMOVED: tuple[str, ...] = (
    "is_digit", "is_alpha", "is_alphanumeric", "is_whitespace", "is_upper",
    "is_lower", "char_to_upper", "char_to_lower", "to_string",
)

DOMAINS = _spec_list("builtin-names:domains")
PREFIX_LESS = _spec_list("builtin-names:prefix-less")
PARSERS = _spec_list("builtin-names:parsers")
ASYNC = _spec_list("builtin-names:async")


def refusal(name: str) -> str | None:
    """Why *name* breaks spec §9.1.1, or None when it follows it."""
    if name in PREFIX_LESS or name in PARSERS or name in ASYNC:
        return None
    if name.startswith("parse_"):
        return f"{name!r} is a parser that rule 8 does not list"
    words = name.split("_")
    if "to" in words:
        at = words.index("to")
        source, target = "_".join(words[:at]), "_".join(words[at + 1:])
        if source in DOMAINS and target in DOMAINS:
            return None
        return (f"{name!r} is a conversion, so each side of `_to_` must be a"
                f" domain; {source!r} and {target!r} are not both")
    if "is" in words:
        at = words.index("is")
        source = "_".join(words[:at])
        if source in DOMAINS and at + 1 < len(words):
            return None
        return f"{name!r} is a predicate, so it must be `domain_is_property`"
    if words[0] in DOMAINS and len(words) > 1:
        return None
    return (f"{name!r} starts with no domain of rule 6 and is not a"
            " name rule 4, 8 or 9 lists")


_NAMES = sorted(item["name"] for item in builtins_payload()["items"])

#: A name beginning `vera_` is the library's own (the maths library's
#: helpers and the two bits conversions, #1731), outside the rule for a
#: user's built-in; the `vera_` namespace, its own pull request, takes it
#: out of the listing.  Until it merges the listing holds it and the rule
#: refuses it, which these cells pin.
_LIBRARY_PRIVATE = pytest.mark.xfail(
    strict=True, raises=AssertionError,
    reason="the `vera_` namespace, its own pull request, keeps a library "
           "name out of `vera builtins`; until it merges the listing holds one")


@pytest.mark.parametrize("name", [
    pytest.param(name, marks=_LIBRARY_PRIVATE) if name.startswith("vera_") else name
    for name in _NAMES])
def test_every_built_in_name_follows_the_rule(name: str) -> None:
    assert refusal(name) is None, refusal(name)


def test_the_spec_lists_are_read() -> None:
    """The four lists are where the test looks, and each name rule 4, 8
    or 9 lists is a built-in (a listed name not registered is stale)."""
    assert {"string", "float", "int"} <= DOMAINS
    assert {"abs", "nan", "infinity", "atan2", "e"} <= PREFIX_LESS
    assert PARSERS == {"parse_int", "parse_nat", "parse_float64",
                       "parse_bool"}
    assert ASYNC == {"async", "await"}
    assert PREFIX_LESS | PARSERS | ASYNC <= set(_NAMES)


# The rule itself, on names that are not in the registry: what it refuses
# and what it accepts, so a test that passes cannot be one that accepts
# everything.
@pytest.mark.parametrize("name", [
    *REMOVED, "to_float", "string_to_thing", "is", "string", "string_is",
    "parse_decimal", "async_all",
])
def test_the_rule_refuses(name: str) -> None:
    assert refusal(name) is not None


@pytest.mark.parametrize("name", [
    "int_to_string", "string_is_digit", "string_capitalize", "float_is_nan",
    "string_to_bytes", "abs",
])
def test_the_rule_accepts(name: str) -> None:
    assert refusal(name) is None


# A tracked file names no removed built-in.  The class: a document, a
# comment, a diagnostic or a test's prose still naming a function the
# language no longer has.  The records of history name them by design,
# and the two files that hold a call of one to be refused must.  A removed
# name written as the counter-example of the naming rule, "(not
# `to_string`)", names it as what not to write, and is not a member.

#: Paths (a file, or a folder ending in `/`) that may name a removed one.
_MAY_NAME = (
    "CHANGELOG.md", "HISTORY.md", "changelog.d/",
    "tests/test_builtin_names_509.py",
    "tests/test_string_classifiers_509.py",
)

_NAMED = re.compile(r"(?<!not `)\b(" + "|".join(REMOVED) + r")\b")


def _naming(text: str) -> list[str]:
    return [found.group(1) for found in _NAMED.finditer(text)]


def _tracked_files() -> list[str]:
    listed = subprocess.run(
        ["git", "ls-files", "-z"], cwd=ROOT, capture_output=True,
        check=True, timeout=60,
    )
    return [path for path in listed.stdout.decode("utf-8").split("\0")
            if path and not path.startswith(_MAY_NAME)]


def test_no_tracked_file_names_a_removed_built_in() -> None:
    hits = []
    read = 0
    for path in _tracked_files():
        try:
            text = (ROOT / path).read_text(encoding="utf-8")
        except (UnicodeDecodeError, FileNotFoundError, IsADirectoryError):
            continue
        read += 1
        for number, line in enumerate(text.splitlines(), start=1):
            hits.extend(f"{path}:{number}: {name}" for name in _naming(line))
    assert read > 100, f"the scan read {read} files"
    assert not hits, "\n".join(hits)


def test_the_scan_tells_a_removed_name_from_its_neighbours() -> None:
    """The scan finds a removed name as a whole identifier, and no name
    that holds one, and passes the naming rule's counter-example."""
    assert _naming("calls `to_string(@Int.0)` and is_digit") == [
        "to_string", "is_digit"]
    assert _naming("call $:to_string") == ["to_string"]
    assert _naming("`int_to_string`, `string_is_digit`, `is_digits`") == []
    assert _naming("`int_to_string` (not `to_string`)") == []
