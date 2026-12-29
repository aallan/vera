"""What one namespace can see through its imports — ONE derivation.

A Vera program is a set of namespaces: the entry file, and every module the
resolver reached.  What a declaration in one of them may NAME is decided by
that namespace's own ``import`` list — spec §8.6.4 makes visibility a property
of the importer, not of the module — and both the checker and code generation
need the answer for every module, not only for the entry file: the checker to
register a module's signatures and to check its bodies, code generation to
measure the WASM width of every type those signatures name.

Each used to answer it separately.  The checker registered a module's
declarations with none of the module's own imports in scope, so a data type
the module imported fell through to an opaque placeholder (#1489); code
generation registered them the same way, so the same type came out with no
WASM representation and a direct ``match`` on the module's result dropped its
caller (#1493).

Each function below is the only place its question is answered:

* :func:`imported_paths` — the module paths a namespace imports directly.
* :func:`reachable_paths` — the module paths a namespace's imports reach,
  transitively.  The checker's module view reads it, and so does the
  resolver pass's constructor fallback (:mod:`vera.binding`, #1513).
* :func:`modules_visible_to` — the resolved modules a namespace can reach,
  with ``direct`` re-derived against its own import list.

Which declaration each imported name is, is the binder's to answer
(:func:`vera.binding.import_tables`), once for every reader (#2050).
"""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import replace

from vera import ast
from vera.resolver import ResolvedModule

__all__ = [
    "imported_paths",
    "modules_visible_to",
    "reachable_paths",
]


def imported_paths(program: ast.Program) -> list[tuple[str, ...]]:
    """The module paths *program* imports directly, each once, in the order
    its statements first name them."""
    return list(dict.fromkeys(tuple(imp.path) for imp in program.imports))


def reachable_paths(
    program: ast.Program,
    programs: Mapping[tuple[str, ...], ast.Program],
) -> list[tuple[str, ...]]:
    """The paths of the modules *program*'s imports reach, transitively.

    *programs* maps each resolved module's path to its program.  A path
    missing from it did not resolve and is skipped.  The walk goes in import
    order, depth first, so the list is a function of the source alone.
    """
    out: list[tuple[str, ...]] = []
    seen: set[tuple[str, ...]] = set()
    frontier = list(reversed([
        path for path in imported_paths(program)
        if path in programs]))
    while frontier:
        path = frontier.pop()
        if path in seen:
            continue
        seen.add(path)
        out.append(path)
        frontier.extend(reversed([
            p for p in imported_paths(programs[path])
            if p in programs
        ]))
    return out


def modules_visible_to(
    program: ast.Program, resolved: Sequence[ResolvedModule],
) -> list[ResolvedModule]:
    """The resolved modules *program* can reach, re-scoped to *program*.

    The same objects the entry resolved, with ``direct`` recomputed against
    *program*'s own import list: what is transitive from the entry may be a
    direct import here, and §8.6.4 visibility is a property of the importer,
    not of the module.  A path the entry never resolved is skipped — the
    resolver reaches every transitive import, so a missing one did not
    resolve, and a name it would have supplied then misses loudly rather than
    binding something else.

    Walked in import order, so the list is a function of the source alone.
    """
    by_path = {m.path: m for m in resolved}
    direct = set(imported_paths(program))
    return [
        replace(by_path[path], direct=path in direct)
        for path in reachable_paths(
            program, {m.path: m.program for m in resolved})
    ]
