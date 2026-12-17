"""Every built-in name follows spec §9.1.1 (#509).

The class: a registered built-in whose name breaks the naming rule.  This
file reads the registry `vera builtins --json` prints
(`vera.introspect.builtins_payload`) and holds every name in it to the
rule, as spec §9.1.1 states it:

- a name with a `to` word is `source_to_target`, each side one of the
  domains rule 6 lists;
- a name with an `is` word is `domain_is_predicate`;
- every other name starts with a domain rule 6 lists, or is one of the
  prefix-less names rule 4 lists.

The two lists are read from the spec itself, between the
`builtin-names:domains` and `builtin-names:prefix-less` markers, so the
spec is the one place they are written.  A name the rule refuses that
this change does not rename is a strict expected failure here, with the
reason; renaming one turns its cell green, and the strict mark then fails
until the entry is removed.
"""

from __future__ import annotations

import re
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


DOMAINS = _spec_list("builtin-names:domains")
PREFIX_LESS = _spec_list("builtin-names:prefix-less")


def refusal(name: str) -> str | None:
    """Why *name* breaks spec §9.1.1, or None when it follows it."""
    if name in PREFIX_LESS:
        return None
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
            " prefix-less name of rule 4")


#: Names the rule refuses that are not renamed here, each with its reason.
NOT_RENAMED: dict[str, str] = {
    "parse_nat": "`parse` is a verb, not a domain: the naming of the parsers is a decision of its own",
    "parse_int": "`parse` is a verb, not a domain: the naming of the parsers is a decision of its own",
    "parse_float64": "`parse` is a verb, not a domain: the naming of the parsers is a decision of its own",
    "parse_bool": "`parse` is a verb, not a domain: the naming of the parsers is a decision of its own",
    "async": "an `Async` operation spelt as a function: a decision of its own",
    "await": "an `Async` operation spelt as a function: a decision of its own",
}

_NAMES = sorted(item["name"] for item in builtins_payload()["items"])


@pytest.mark.parametrize("name", [
    pytest.param(name, marks=pytest.mark.xfail(
        strict=True, reason=NOT_RENAMED[name]))
    if name in NOT_RENAMED else name
    for name in _NAMES
])
def test_every_built_in_name_follows_the_rule(name: str) -> None:
    assert refusal(name) is None, refusal(name)


def test_every_name_not_renamed_is_registered() -> None:
    """An entry for a name the registry no longer holds is stale."""
    assert set(NOT_RENAMED) <= set(_NAMES)


def test_the_spec_lists_are_read() -> None:
    """The two lists are where the test looks, and each prefix-less name
    is a built-in (a name in rule 4 that is not registered is stale)."""
    assert {"string", "float", "int"} <= DOMAINS
    assert {"abs", "nan", "infinity", "atan2", "e"} <= PREFIX_LESS
    assert PREFIX_LESS <= set(_NAMES)


# The rule itself, on names that are not in the registry: what it refuses
# and what it accepts, so a test that passes cannot be one that accepts
# everything.
@pytest.mark.parametrize("name", [
    "to_string", "is_digit", "is_whitespace", "char_to_upper",
    "char_to_lower", "to_float", "string_to_thing", "is", "string",
    "string_is",
])
def test_the_rule_refuses(name: str) -> None:
    assert refusal(name) is not None


@pytest.mark.parametrize("name", [
    "int_to_string", "string_is_digit", "string_capitalize", "float_is_nan",
    "string_to_bytes", "abs",
])
def test_the_rule_accepts(name: str) -> None:
    assert refusal(name) is None
