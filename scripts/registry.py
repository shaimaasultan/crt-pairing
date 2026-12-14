"""The registry of theorem checks.

Every theorem of CRT.lean has one check function, registered under its Lean
name with ``@theorem("lean_name", "section")``. A check tests the theorem's
statement on many concrete values and returns how many cases it checked. It
raises ``AssertionError`` (through ``ensure``) at the first counterexample.

A Lean theorem is proved for all values; a check can only test finitely many.
So a check confirms the statement computationally on its range, and would
catch a wrong statement or a wrong Python port of a definition; it is not a
proof. Each check's docstring says what range it covers.

Usage::

    from registry import THEOREMS
    THEOREMS["crt_unique"]()            # -> number of cases checked
    THEOREMS["crt_unique"](bound=40)    # most checks take a size bound
"""

from __future__ import annotations

from typing import Callable

THEOREMS: dict[str, Callable[..., int]] = {}
SECTIONS: dict[str, str] = {}


def theorem(lean_name: str, section: str):
    """Register a check function as the check for Lean theorem ``lean_name``."""
    def deco(f):
        if lean_name in THEOREMS:
            raise ValueError(f"duplicate check for {lean_name}")
        f.lean_name = lean_name
        f.section = section
        THEOREMS[lean_name] = f
        SECTIONS[lean_name] = section
        return f
    return deco


def ensure(cond: bool, *context) -> None:
    """Fail with the given context if ``cond`` is false."""
    if not cond:
        raise AssertionError("counterexample: " + ", ".join(map(repr, context)))
