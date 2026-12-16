# Computational checks of CRT.lean in Python

This folder holds a Python version of every definition and theorem in
[`CRT.lean`](../CRT.lean): **47 definitions** and **245 theorems**.

- Each definition becomes a function or class with the same name. It
  computes exactly what the Lean definition computes.
- Each theorem has a check function that tests its statement on many values.
- Every docstring explains its definition or theorem and gives worked
  examples that run as doctests.

You need only Python 3.9 or later. There are no packages to install.

## What the checks do and do not show

The Lean file *proves* each theorem for all values. A check *tests* it on
finitely many values: all small cases exhaustively, plus random cases. Each
docstring says which range it covers. So the checks:

- confirm each statement on concrete numbers, and print the counterexample if
  a statement or a Python port is wrong;
- show how to use every definition, with real examples;
- make the results usable without Lean, e.g. to compute `crt`, `crtList`,
  `g`, `R` or `totient`.

They are not proofs. For the proofs, check the Lean file with `lean CRT.lean`.

## Running

From the repository root:

```powershell
python scripts/verify_all.py
```

This runs all 245 checks (about 2.6 million cases; 10–80 seconds), all 322
docstring examples, and a coverage test. The coverage test reads `CRT.lean`
and confirms that every theorem and definition in it has a Python version.

```text
checks: 245 theorems, 2619715 cases, 22.4s, all pass
doctests: 322/322 examples pass
coverage: 245/245 theorems, 47/47 definitions
```

Other ways to run it:

```powershell
python scripts/verify_all.py crt_unique R_jump_iff     # chosen theorems
```

```powershell
python scripts/verify_all.py --module thm_e_theorem6   # one file
```

```powershell
python scripts/thm_j_higher_staircases.py              # Theorem 10 tables
```

```powershell
python scripts/verify_all.py --list                    # every theorem, its section and file
```

```powershell
python scripts/verify_all.py --describe crtList        # the description of a name
```

```powershell
python scripts/verify_all.py --coverage                # only the coverage test
```

```powershell
python scripts/verify_all.py --doctest                 # only the examples
```

The exit status is 0 when everything passes, so the runner can be used in CI.

## Using the definitions

```python
import sys; sys.path.insert(0, "scripts")
from crt_defs import crt, crtList, g, oddLcm, R, totient, crtIso

crt(2, 5, 1, 2)                 # 7: x ≡ 1 (mod 2), x ≡ 2 (mod 5)
crtList([3, 4, 5], [1, 2, 3])   # 58
g(27) == oddLcm(27) * R(27)     # True  (Theorem 5)
R(27), R(26)                    # (42525, 4725): a jump at the odd composite 27
totient(30)                     # 8
crtIso(3, 4).toFun(11)          # (2, 3): ℤ/12 ≅ ℤ/3 × ℤ/4
```

And to run one check from Python:

```python
from registry import THEOREMS
import thm_d_theorem5
THEOREMS["g_eq_oddLcm_mul_R"](bound=150)   # number of cases checked
```

## The Mathlib contributions

Three results of the paper are not in Mathlib and have been rewritten as proposed
additions to it (not yet submitted; see the main README). The checks here test the
CRT.lean statements they come from:

| Proposed Mathlib theorem | CRT.lean theorem | Check |
|---|---|---|
| `Nat.exists_modEq_list_iff`, `Nat.exists_modEq_finset_iff` | `crt_general_list`, `crt_general_fin` | `thm_i_general_families.py` |
| `Nat.prod_filter_odd_eq_lcm_mul_oddProdLcmRatio` (Theorem 5) | `g_eq_oddLcm_mul_R` | `thm_d_theorem5.py` |
| `Nat.oddProdLcmRatio_succ_ne_iff` (Theorem 6) | `R_jump_iff` | `thm_e_theorem6.py` |

To run just these four checks:

```
python verify_all.py crt_general_list crt_general_fin g_eq_oddLcm_mul_R R_jump_iff
```

Mathlib's `oddProdLcmRatio x` is the ratio `R x` of CRT.lean. The Mathlib versions have
their own, new proofs, so these checks test the statements, not those proofs; the proofs
are checked by Lean when the Mathlib files are built.

## Files

| File | Contents |
| --- | --- |
| `lean_semantics.py` | Lean's arithmetic: `x % 0 = x`, `x / 0 = 0`, truncated `-`, Euclidean `%` on integers, `∣`, `Coprime`. |
| `crt_defs.py` | The 47 definitions, in the order of CRT.lean, with the table `LEAN_DEFINITIONS`. |
| `registry.py` | The `@theorem` decorator that links each check to its Lean name. |
| `thm_a_two_moduli.py` | §1–§9: Bézout, Theorem 2, the 2 × 5 grid, digits, three moduli (29 theorems). |
| `thm_b_n_moduli.py` | §10–§12: Theorems 3 and 4, `xgcd`/`crt`/`crtList`, ℤ/ab ≅ ℤ/a × ℤ/b, Appendix A checks (32). |
| `thm_c_odd_product.py` | §13: `g(x)`, its factorial formula, `g(x)` in ℤ/n (14). |
| `thm_d_theorem5.py` | §13, Theorem 5: sums and products, primes, `v`, `oddLcm`, `N`, `e`, `R`, `c`, `Sfac` (62). |
| `thm_e_theorem6.py` | §13, Theorem 6: the jump rule, where each prime first enters the ratio, and its prime staircase and the waiting primes (24). |
| `thm_f_isomorphisms.py` | `crtIso`, CRT for non-coprime moduli, Theorem 2 by counting, ℤ/M ≅ ∏ ℤ/mᵢ (21). |
| `thm_g_integers_factorisation.py` | Theorem 2 for integers, the fundamental theorem of arithmetic (11). |
| `thm_h_units_totient.py` | `crtPiIso`, units, counting lemmas, Euler's totient (14). |
| `thm_i_general_families.py` | CRT for n non-coprime moduli, units as a group isomorphism, families `Fin k → ℕ`, integer moduli (25). |
| `thm_j_higher_staircases.py` | Appendix D, Theorem 10: `P^j` enters the ratio at `(2j + 1)P`, the 5*P* and 7*P* staircases, and Corollary D1, how long each power stays (13). Run it directly to print where each power enters, how long it stays, and where the pattern stops. |
| `verify_all.py` | The runner. |

## Naming

- Definitions keep their Lean names: `crtList` in Lean is `crtList` here. The
  one exception is `UnitsMod.mul`, which becomes `UnitsMod_mul`.
- The check for the theorem `foo` is the function `check_foo`, registered
  under the name `foo`, so `verify_all.py foo` runs it.
- A theorem whose name has a dot, such as `Prime.dvd_mul`, has the check
  `check_Prime_dvd_mul`, registered as `Prime.dvd_mul`.
- Lean structures (`FinRingIso`, `FinPiRingIso`, `FinUnitsIso`) become
  classes. Each has a `laws()` method that checks the structure's proof
  fields (inverse maps, `+`, `·`, `1`) on every element.
