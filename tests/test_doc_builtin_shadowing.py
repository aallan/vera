"""Tests for scripts/check_doc_builtin_shadowing.py (#819).

The gate fails CI when a documentation example *defines* a function named
after a built-in or a library function (which `vera check` rejects with E151). It exists
because the other doc validators only *parse* example blocks, so an
E151-shadowing example would otherwise slip through — as several did in
SKILL.md / DE_BRUIJN.md after the E151 work (#817), caught only by a manual
audit.
"""

from __future__ import annotations

import importlib.util
from pathlib import Path

# scripts/ is not a package — load the module by path (same convention as
# tests/test_build_site.py).
_SCRIPT = Path(__file__).parent.parent / "scripts" / "check_doc_builtin_shadowing.py"


def _load():
    spec = importlib.util.spec_from_file_location("check_doc_builtin_shadowing", _SCRIPT)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


_mod = _load()
reject_names = _mod.reject_names


def find_shadowing_defs(source: str, reject: frozenset[str]) -> list[tuple[int, str]]:
    """The gate's findings in one Vera fence holding *source*, by its lines."""
    found = _mod.find_shadowing_defs(f"```vera\n{source}```\n", reject)
    return [(line - 1, name) for line, name in found]


def test_reject_set_is_the_names_e151_refuses() -> None:
    """The reject set is the checker's: the built-ins (`clamp`, `abs`) and
    the library's functions (`option_map`), which a program may not
    declare either (E151)."""
    from vera.checker.registration import builtin_reject_names

    reject = reject_names()
    assert reject == builtin_reject_names()
    assert {"clamp", "abs", "option_map", "json_get"} <= reject


def test_flags_top_level_builtin_redefinition() -> None:
    reject = reject_names()
    assert find_shadowing_defs("public fn clamp(@Int, @Int, @Int -> @Int)\n", reject) == [
        (1, "clamp")
    ]


def test_flags_where_block_builtin_helper() -> None:
    """A `where`-block helper named after a built-in is the cascade case from
    #815 — it must be flagged too (no visibility keyword)."""
    reject = reject_names()
    src = "public fn f(@Int -> @Int) { abs(@Int.0) }\nwhere {\n  fn abs(@Int -> @Int) { 0 - @Int.0 }\n}\n"
    assert (3, "abs") in find_shadowing_defs(src, reject)


def test_flags_generic_forall_builtin_redefinition() -> None:
    """A `forall<...> fn <builtin>` generic header still redefines the built-in
    and would E151, so the regex must look past the generic header — including a
    `where`-bounded one with nested `<...>` (CR #821 review)."""
    reject = reject_names()
    assert find_shadowing_defs(
        "public forall<T> fn abs(@T -> @T)\n", reject) == [(1, "abs")]
    assert find_shadowing_defs(
        "private forall<T where Eq<T>> fn clamp(@T -> @T)\n", reject) == [
        (1, "clamp")
    ]
    # A genuinely nested header with multiple `>` pairs (`Map<K, V>` inside
    # `Ord<...>` inside `forall<...>`) must still match — the greedy
    # `forall<.*>` has to look past every inner `>` to the one before `fn`.
    assert find_shadowing_defs(
        "public forall<T where Ord<Map<K, V>>> fn max(@T -> @T)\n", reject) == [
        (1, "max")
    ]
    # A generic helper with a non-built-in name is still ignored.
    assert find_shadowing_defs(
        "forall<T> fn my_helper(@T -> @T)\n", reject) == []


def test_ignores_non_builtin_name() -> None:
    reject = reject_names()
    assert find_shadowing_defs("public fn clamp_to_range(@Int -> @Int)\n", reject) == []


def test_flags_a_library_function() -> None:
    """A library function's name is refused as a built-in's is (E151)."""
    reject = reject_names()
    assert find_shadowing_defs("fn option_map(@Int -> @Int)\n", reject) == [
        (1, "option_map")]


def test_reads_vera_fences_alone() -> None:
    """Prose, another language and an untagged fence define nothing; the
    documentation gate reports the untagged fence."""
    reject = reject_names()
    line = "fn abs(@Int -> @Int)\n"
    assert _mod.find_shadowing_defs(line, reject) == []
    assert _mod.find_shadowing_defs(f"```text\n{line}```\n", reject) == []
    assert _mod.find_shadowing_defs(f"```\n{line}```\n", reject) == []
    assert _mod.find_shadowing_defs(f"text\n\n```vera\n{line}```\n", reject) == [(4, "abs")]


def test_a_nested_checkout_is_not_a_doc_surface(tmp_path: Path) -> None:
    """#1374 — `scripts/check_corpus_differential.py` materialises a base
    checkout under `.corpus-differential/`, and the walk descended into it.

    Every one of that checkout's `spec/09-standard-library.md` definitions is
    then reported as a doc example redefining a built-in, so running the
    documented burndown instrument turns `pytest tests/` red — which reads as
    a regression from whatever change is in flight.  The tree belongs to
    another revision of this repo and is not an authored doc surface of THIS
    one, so it must not be walked at all.
    """
    root = tmp_path / "repo"
    (root / "spec").mkdir(parents=True)
    (root / "spec" / "real.md").write_text(
        "Authored surface.\n", encoding="utf-8")
    base = root / ".corpus-differential" / "vera-base-abc123456789"
    (base / "spec").mkdir(parents=True)
    (base / ".git").write_text("gitdir: elsewhere\n", encoding="utf-8")
    (base / "spec" / "09-standard-library.md").write_text(
        "```vera\nfn abs(@Int -> @Int)\n```\n", encoding="utf-8")

    found = {f.relative_to(root).as_posix() for f in _mod.doc_files(root)}
    assert "spec/real.md" in found, found
    assert not [f for f in found if f.startswith(".corpus-differential/")], (
        f"the base checkout was walked: {sorted(found)}"
    )


def test_any_nested_checkout_is_pruned_not_just_that_one_name(
    tmp_path: Path,
) -> None:
    """The rule is "a tree carrying its own `.git` is another repo", not a
    name list.

    `--work-dir` is settable, so the directory need not be called
    `.corpus-differential` at all; and a stray clone or worktree under the
    repo root is the same hazard whatever it is called.  Pinning the general
    rule keeps a renamed work dir from re-opening this.
    """
    root = tmp_path / "repo"
    (root / "spec").mkdir(parents=True)
    (root / "spec" / "real.md").write_text("Fine.\n", encoding="utf-8")
    nested = root / "scratch-checkout"
    (nested / "spec").mkdir(parents=True)
    (nested / ".git").mkdir()
    (nested / "spec" / "x.md").write_text(
        "```vera\nfn abs(@Int -> @Int)\n```\n", encoding="utf-8")

    found = {f.relative_to(root).as_posix() for f in _mod.doc_files(root)}
    assert found == {"spec/real.md"}, found


def test_a_renamed_checkout_with_a_git_FILE_is_pruned(tmp_path: Path) -> None:
    """A worktree's `.git` is a FILE, not a directory — outside `_SKIP_DIRS`.

    The two cells above cover the file form only under `.corpus-differential`,
    which `_SKIP_DIRS` prunes by name anyway, and the directory form elsewhere.
    So both stay green if `.exists()` becomes `.is_dir()` — and a worktree
    under any other `--work-dir` would be scanned again (PR #1372 review).
    `git worktree add` produces exactly this shape, which is what the
    differential creates.
    """
    root = tmp_path / "repo"
    (root / "spec").mkdir(parents=True)
    (root / "spec" / "real.md").write_text("Fine.\n", encoding="utf-8")
    nested = root / "my-other-base"
    (nested / "spec").mkdir(parents=True)
    (nested / ".git").write_text(
        "gitdir: /elsewhere/.git/worktrees/base\n", encoding="utf-8")
    (nested / "spec" / "x.md").write_text(
        "```vera\nfn abs(@Int -> @Int)\n```\n", encoding="utf-8")

    found = {f.relative_to(root).as_posix() for f in _mod.doc_files(root)}
    assert found == {"spec/real.md"}, found


def test_repo_docs_are_clean() -> None:
    """The shipped docs must currently pass the gate (the #817 cleanup holds)."""
    root = Path(__file__).parent.parent
    reject = reject_names()
    offenders = {
        f"{md.relative_to(root).as_posix()}:{ln}:{name}"
        for md in _mod.doc_files(root)
        for ln, name in _mod.find_shadowing_defs(md.read_text(encoding="utf-8"), reject)
    }
    assert offenders == set(), f"doc examples redefine built-ins: {sorted(offenders)}"
