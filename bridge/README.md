# Mathlib bridge

`MathlibBridge.lean` connects `CRT.lean` (in the folder above, core Lean only) to
[Mathlib](https://github.com/leanprover-community/mathlib4). It proves that CRT.lean's
definitions agree with Mathlib's, and restates the paper's results in Mathlib's vocabulary, so
that Mathlib users can apply them.

It compiles against Mathlib v4.36.0 (Lean 4.36.0), with no `sorry` and only the standard axioms.
`CRT.lean` does not depend on it.

## Building

This downloads Mathlib v4.36.0 and its prebuilt cache (several GB). The first build takes
several minutes, most of it loading Mathlib:

```
cd bridge
lake exe cache get
lake build
```

## What it links

| CRT.lean | Mathlib | Bridge theorem |
|---|---|---|
| `Prime p` | `Nat.Prime p` | `prime_iff` |
| `v p m` | `multiplicity`, `padicValNat` | `v_eq_multiplicity`, `v_eq_padicValNat` |
| `totient n` | `Nat.totient n` | `totient_eq` |
| `crt a b r s` | `Nat.chineseRemainder` | `crt_eq_chineseRemainder` |
| `crtList` | `Nat.chineseRemainderOfList` | `crtList_eq_chineseRemainderOfList` |
| integer CRT | `Int.ModEq` (`[ZMOD m]`) | `crt_int_modEq`, `crtListInt_modEq` |
| `crtIso` | `ZMod.chineseRemainder` | `crtIso_eq_chineseRemainder` |
| `crtPiIso` | `ZMod.prodEquivPi` | `crtPiIso_eq_prodEquivPi` |
| `crtUnitsIso` | `(ZMod n)ˣ`, `MulEquiv.prodUnits` | `crtUnitsIso_eq_prodUnits` |
| `crt_general_list` | `Nat.ModEq`, `Nat.chineseRemainder'` | `crt_general_modEq` |
| `g (2k+1)` | `(2k+1)‼` | `g_odd_eq_doubleFactorial` |
| factorisation | `Nat.primeFactorsList` | `perm_primeFactorsList` |
| Theorem 5 | `Finset` products, `Finset.lcm`, `Nat.Prime` | `theorem5`, `theorem5'` |
| Theorem 6 | `Nat.Prime`, `Odd` | `theorem6`, `R_jump_iff_natPrime` |
| A prime always waits to enter the ratio (`waitingCount x > 0` for `x ≥ 3`) | Bertrand's postulate, `Nat.exists_prime_lt_and_le_two_mul` | `exists_waiting_prime`, `waitingCount_pos`, `primeCountR_lt_oddPrimeCount` |

The header of `MathlibBridge.lean` has the full list.

## The CRT ratio and Chebyshev's ψ

`RatioPsi.lean` links Theorem 5's ratio to Chebyshev's function ψ from Mathlib's
`Mathlib/NumberTheory/Chebyshev.lean`. It proves `lcm 1..x = 2^⌊log₂ x⌋ · lcm(odd k ≤ x)`
(`lcmUpto_eq`) and, from Mathlib's `ψ n = log (lcm 1..n)`, the exact identity

    log (ratio x) = log (∏ odd k ≤ x, k) - ψ x + ⌊log₂ x⌋ · log 2      (log_ratio_eq)

So the ratio error `log (ratio x) - (log (∏ odd k ≤ x, k) - x)` is `x - ψ x` plus a term in
`[0, log x]`, and for any bound at least `log x` the two have the same `O`-size
(`isBigO_ratioError_iff`). Von Koch's theorem, RH ↔ ψ(x) = x + O(√x log² x), is not in Mathlib.
Taking it as an explicit hypothesis, `rh_iff_ratioError_of_vonKoch` states RH as
`log (ratio x) = log (∏ odd k ≤ x, k) - x + O(√x log² x)`. This is a restatement of RH, not
progress towards proving it: the paper's exact formulas are Chebyshev-type identities, and
such identities are not known to control ψ to within √x.

It compiles against Mathlib v4.36.0 with no `sorry` and only the standard axioms
(12 theorems, 2 definitions). Build it with `lake build RatioPsi`.

## Relation to the Mathlib contributions (in preparation)

The bridge only translates statements: its proofs rely on `CRT.lean`, which Mathlib cannot
import. Several of the results it translates are not in Mathlib at all, so they have also been
rewritten as proposed additions to Mathlib itself, with new, self-contained proofs in Mathlib's
style:

| Bridge theorem | Proposed Mathlib theorem | Proposed file |
|---|---|---|
| `crt_general_modEq` | `Nat.exists_modEq_list_iff`, `Nat.exists_modEq_finset_iff` | `Mathlib/Data/Nat/ChineseRemainderGeneral.lean` |
| `theorem5` | `Nat.prod_filter_odd_eq_lcm_mul_oddProdLcmRatio`, `Nat.doubleFactorial_eq_lcm_mul_oddProdLcmRatio` | `Mathlib/NumberTheory/OddProductLcm.lean` |
| `theorem6` | `Nat.oddProdLcmRatio_succ_ne_iff` | `Mathlib/NumberTheory/OddProductLcm.lean` |
| `exists_waiting_prime`, `primeCountR_lt_oddPrimeCount` (Theorem 9) | `Nat.exists_prime_odd_div_three_lt_le`, `Nat.card_primeFactors_oddProdLcmRatio_lt` | `Mathlib/NumberTheory/OddProductLcm.lean` |

Theorems 7 and 8 and the rest of Theorem 9, which the bridge does not restate, are added there too:
`Nat.Prime.dvd_oddProdLcmRatio_iff`, `Nat.primeFactors_oddProdLcmRatio`,
`Nat.primeFactors_oddProdLcmRatio_three_mul` and `Nat.card_filter_prime_odd_eq`.

The CRT contribution also adds `Nat.gcd_lcm_distrib_left` and `Nat.lcm_gcd_distrib_left` to
`Mathlib/Data/Nat/Factorization/Basic.lean`. The new Theorem 5 proof uses Legendre's formula
and prime factorizations instead of CRT.lean's argument.

These target current Mathlib `master` (Lean 4.37.0-rc2), not the v4.36.0 used here. They build
there and pass Mathlib's linters, with no `sorry` and only the standard axioms. They have **not
yet been submitted**; acceptance is up to Mathlib's maintainers. If they are merged, the
corresponding bridge theorems could be stated as consequences of the Mathlib ones.
