"""Run the computational checks of CRT.lean, the Mathlib bridge and the
Mathlib contribution.

Usage (from the ``scripts`` folder, or with ``python scripts/verify_all.py``):

    python verify_all.py                    # every check, the doctests, coverage
    python verify_all.py crt_unique R_jump_iff     # only these theorems
    python verify_all.py --module thm_e_theorem6   # one module
    python verify_all.py --list             # list the theorems and their sections
    python verify_all.py --coverage         # only: is every Lean name covered?
    python verify_all.py --doctest          # only: run the docstring examples
    python verify_all.py --describe crt     # print the docstring of a name

Every theorem of CRT.lean has a check ``check_<name>`` in one of the modules
``thm_*.py``; every definition has a Python version in ``crt_defs.py``. The
theorems of ``bridge/MathlibBridge.lean`` have checks in ``bridge_checks.py``
(registered as ``Bridge.<name>``), and those of the Mathlib contribution
``OddProductLcm.lean`` in ``mathlib_contrib_checks.py`` (as ``Nat.<name>``),
and those of ``bridge/RatioPsi.lean`` in ``ratio_psi_checks.py`` (as
``RatioPsi.<name>``);
their definitions are in ``mathlib_terms.py``. A check
tests the statement on many values and fails with a counterexample if it is
wrong. The Lean file proves the theorems for all values; these scripts test
them on finitely many, so they confirm the statements and the Python ports.
They are not proofs.

Exit status is 0 when everything passes, 1 otherwise.
"""

from __future__ import annotations

import argparse
import doctest
import importlib
import re
import sys
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

MODULES = [
    "thm_a_two_moduli",
    "thm_b_n_moduli",
    "thm_c_odd_product",
    "thm_d_theorem5",
    "thm_e_theorem6",
    "thm_f_isomorphisms",
    "thm_g_integers_factorisation",
    "thm_h_units_totient",
    "thm_i_general_families",
    "thm_j_higher_staircases",
    "bridge_checks",
    "mathlib_contrib_checks",
    "ratio_psi_checks",
]
DOC_MODULES = ["lean_semantics", "crt_defs", "mathlib_terms"] + MODULES
LEAN_FILE = HERE.parent / "CRT.lean"
BRIDGE_FILE = HERE.parent / "bridge" / "MathlibBridge.lean"
RATIO_PSI_FILE = HERE.parent / "bridge" / "RatioPsi.lean"
CONTRIB_FILE = (HERE.parent / "contrib" / "mathlib4" / "Mathlib" / "NumberTheory"
                / "OddProductLcm.lean")
#: The Lean files whose theorems have checks, with the prefix their checks are
#: registered under. The Mathlib contribution is prepared outside this
#: repository (``contrib/`` is not tracked); it is covered when present.
SOURCES = [
    ("CRT.lean", LEAN_FILE, ""),
    ("MathlibBridge.lean", BRIDGE_FILE, "Bridge."),
    ("OddProductLcm.lean", CONTRIB_FILE, "Nat."),
    ("RatioPsi.lean", RATIO_PSI_FILE, "RatioPsi."),
]


def load_modules(names=MODULES):
    return [importlib.import_module(n) for n in names]


def lean_names(path: Path = LEAN_FILE):
    """The theorem and definition names declared at top level in a Lean file
    (private ones included)."""
    text = path.read_text(encoding="utf-8")
    theorems = re.findall(r"^(?:private\s+)?theorem\s+(\S+)", text, re.M)
    defs = re.findall(r"^(?:private\s+)?(?:noncomputable\s+)?(?:def|structure)\s+(\S+)",
                      text, re.M)
    return theorems, defs


def coverage() -> bool:
    """Is every theorem and definition of each Lean file covered in Python?"""
    from crt_defs import LEAN_DEFINITIONS
    from mathlib_terms import MATHLIB_DEFINITIONS
    from registry import THEOREMS
    load_modules()
    definitions = {**LEAN_DEFINITIONS, **MATHLIB_DEFINITIONS}
    ok = True
    for label, path, prefix in SOURCES:
        mine = {t for t in THEOREMS
                if (t.startswith(prefix) if prefix else
                    not any(t.startswith(p) for _, _, p in SOURCES if p))}
        if not path.exists():
            print(f"coverage: {label} not found, skipped ({len(mine)} checks kept)")
            continue
        thms, defs = lean_names(path)
        thms = [prefix + t for t in thms]
        defs = [prefix + d for d in defs]
        miss_t = [t for t in thms if t not in THEOREMS]
        miss_d = [d for d in defs if d not in definitions]
        extra = sorted(mine - set(thms))
        print(f"coverage: {label}: {len(thms) - len(miss_t)}/{len(thms)} theorems, "
              f"{len(defs) - len(miss_d)}/{len(defs)} definitions")
        for t in miss_t:
            print(f"  no check for theorem {t}")
        for d in miss_d:
            print(f"  no Python version of definition {d}")
        for t in extra:
            print(f"  check for {t}, which is not in {label}")
        ok = ok and not (miss_t or miss_d or extra)
    return ok


def run_doctests() -> bool:
    failed = attempted = 0
    for name in DOC_MODULES:
        res = doctest.testmod(importlib.import_module(name), verbose=False)
        failed += res.failed
        attempted += res.attempted
    print(f"doctests: {attempted - failed}/{attempted} examples pass")
    return failed == 0


def run_checks(names) -> bool:
    from registry import THEOREMS
    ok = True
    total_cases = 0
    t_all = time.perf_counter()
    width = max(len(n) for n in names) if names else 10
    for name in names:
        f = THEOREMS[name]
        t0 = time.perf_counter()
        try:
            cases = f()
            status = "ok"
        except AssertionError as exc:
            cases, status, ok = 0, f"FAILED  {exc}", False
        dt = time.perf_counter() - t0
        total_cases += cases
        print(f"  {name:<{width}}  {cases:>8} cases  {dt:6.2f}s  {status}")
    print(f"checks: {len(names)} theorems, {total_cases} cases, "
          f"{time.perf_counter() - t_all:.1f}s, "
          f"{'all pass' if ok else 'SOME FAILED'}")
    return ok


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("theorems", nargs="*", help="Lean theorem names to check")
    ap.add_argument("--module", help="run only the checks of this module")
    ap.add_argument("--list", action="store_true", help="list the theorems")
    ap.add_argument("--coverage", action="store_true", help="only the coverage test")
    ap.add_argument("--doctest", action="store_true", help="only the doctests")
    ap.add_argument("--describe", metavar="NAME", help="print a docstring")
    args = ap.parse_args(argv)
    if hasattr(sys.stdout, "reconfigure"):          # ℤ, ≅, … on Windows consoles
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")

    from crt_defs import LEAN_DEFINITIONS
    from registry import SECTIONS, THEOREMS

    if args.module:
        load_modules([args.module])
    else:
        load_modules()

    if args.describe:
        from mathlib_terms import MATHLIB_DEFINITIONS
        obj = (THEOREMS.get(args.describe) or LEAN_DEFINITIONS.get(args.describe)
               or MATHLIB_DEFINITIONS.get(args.describe))
        if obj is None:
            print(f"unknown name {args.describe}")
            return 1
        kind = "theorem" if args.describe in THEOREMS else "definition"
        print(f"{kind} {args.describe}  ({obj.__module__}.{obj.__name__})\n")
        print(obj.__doc__)
        return 0
    if args.list:
        for n, f in THEOREMS.items():
            print(f"{n:<34} {SECTIONS[n]:<40} {f.__module__}")
        print(f"{len(THEOREMS)} theorems")
        return 0
    if args.coverage:
        return 0 if coverage() else 1
    if args.doctest:
        return 0 if run_doctests() else 1

    if args.theorems:
        unknown = [t for t in args.theorems if t not in THEOREMS]
        if unknown:
            print("unknown theorem(s):", ", ".join(unknown))
            return 1
        return 0 if run_checks(args.theorems) else 1

    names = [n for n, f in THEOREMS.items()
             if not args.module or f.__module__ == args.module]
    ok = run_checks(names)
    if not args.module:
        ok = run_doctests() and ok
        ok = coverage() and ok
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
