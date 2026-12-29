"""Vera code generator — AST to WebAssembly compilation."""

from vera.codegen.api import (
    CompileResult,
    ExecuteResult,
    compile,
    dropped_entry_message,
    entry_refusal,
    execute,
    refused_entry,
    unhandled_state_refusal,
)
from vera.codegen.memory import (
    ConstructorLayout,
    _align_up,
    _wasm_type_align,
    _wasm_type_size,
)
from vera.codegen.core import CodeGenerator

__all__ = [
    "CodeGenerator",
    "CompileResult",
    "ConstructorLayout",
    "ExecuteResult",
    "_align_up",
    "_wasm_type_align",
    "_wasm_type_size",
    "compile",
    "dropped_entry_message",
    "entry_refusal",
    "execute",
    "refused_entry",
    "unhandled_state_refusal",
]
