# CRT.lean compared with Mathlib

This compares `CRT.lean` (core Lean 4.36.0, no Mathlib) with Mathlib, Lean's community
mathematics library, as of December 2026.

`CRT.lean` facts: 2,738 lines, 189 theorems, 38 definitions. It checks in about 4 seconds with
`lean CRT.lean`, with no `sorry` and only the standard axioms (`propext`, `Quot.sound`,
`Classical.choice`).

Mathlib names below are given from memory to show where the matching result lives. Check
them against the current Mathlib documentation before citing them.

Legend: ✅ proved · 🟡 partly, or in a different form · ❌ not present

## 1. Coverage, topic by topic

| Topic | CRT.lean | Mathlib | Notes |
|---|---|---|---|
| Bézout's identity | ✅ `bezout`, `xgcd_spec` | ✅ `Nat.gcd_eq_gcd_ab`, `Nat.xgcd` | Equivalent. |
| CRT, two coprime moduli: uniqueness | ✅ `crt_unique` | ✅ via `Nat.ModEq` lemmas | Equivalent. |
| CRT, two coprime moduli: existence | ✅ `crt_exists` (idempotents), `crt_exists_by_counting` (the paper's counting proof) | ✅ `Nat.chineseRemainder` | CRT.lean also has the paper's own counting argument. |
| Computable solution k | ✅ `crt`, with correctness, bound and uniqueness | ✅ `Nat.chineseRemainder` (computable) | Equivalent. |
| CRT for any moduli (r ≡ s mod gcd) | ✅ `crt_general` | ✅ `Nat.chineseRemainder'` | Equivalent. |
| CRT for n moduli, not necessarily coprime | ✅ `crt_general_list` (systems as lists of pairs) | 🟡 not, as far as I know, as one ready-made theorem for natural numbers | Needs gcd(m, lcm(…)) divisibility, proved here one prime power at a time. |
| CRT for integers | ✅ `crt_int_unique`, `crt_int_exists` (integer values, natural-number moduli) | ✅ `Int.ModEq` lemmas, `Int` versions | CRT.lean has no negative moduli. These are rarely needed. |
| n pairwise coprime moduli | ✅ `crtList_unique`, `crtList_exists`, `crtList` | ✅ `Nat.chineseRemainderOfList`, `…OfFinset` | CRT.lean uses lists only; Mathlib also has finsets and indexed families. |
| Ring isomorphism ℤ/ab ≅ ℤ/a × ℤ/b | ✅ `crtIso : FinRingIso (a*b) a b` | ✅ `ZMod.chineseRemainder : ZMod (m*n) ≃+* ZMod m × ZMod n` | CRT.lean's is its own structure on `Fin`, not Mathlib's `RingEquiv`. |
| Ring isomorphism for n moduli | ✅ `crtPiIso : FinPiRingIso M ms`, from `Fin M` to the family `Π i, Fin mᵢ`; also `crtList_ring_iso` on lists | ✅ ring isomorphism to a product indexed by a type | Same shape as Mathlib's; CRT.lean's is its own structure, not `RingEquiv`. |
| CRT in general commutative rings (ideals) | ❌ | ✅ `Ideal.quotientInfRingEquivPiQuotient` | Covers polynomials, Gaussian integers and more. |
| Units: (ℤ/ab)× ≅ (ℤ/a)× × (ℤ/b)×, φ(ab) = φ(a)φ(b) | ✅ `unit_iff_coprime`, `crtIso_units`, `totient`, `totient_mul` | ✅ `ZMod.unitsEquivCoprime`, `Nat.totient_mul` and related lemmas | CRT.lean states the units correspondence as an iff, not as a group isomorphism; its totient proof uses the paper's counting. |
| Primes, Euclid's lemma | ✅ own `Prime`, `Prime.dvd_mul` | ✅ `Nat.Prime`, `Nat.Prime.dvd_mul` | CRT.lean's `Prime` is a separate definition. |
| Exponent of p in n | ✅ own `v` with its main lemmas | ✅ `padicValNat`, `Nat.factorization` | Mathlib's API is far larger. |
| Fundamental theorem of arithmetic | ✅ `fundamental_theorem_of_arithmetic`, `factorisation_unique` | ✅ `Nat.primeFactorsList`, `Nat.primeFactorsList_unique` | Equivalent content. |
| Digit grid, unpairing formulas, digitwise recovery, lcm ≥ 10 criterion | ✅ | ❌ | Specific to the paper. |
| 2 and 3 as the only consecutive sum-and-product pair | ✅ `sum_prod_consecutive_unique` | ❌ | Specific to the paper. |
| Odd product g(x), x! = 2^⌊x/2⌋·⌊x/2⌋!·g(x) | ✅ `fact_split`, `g_odd_formula`, `g_even_formula` | 🟡 `Nat.doubleFactorial` and its lemmas | Mathlib has double factorials but not this exact split. |
| Theorem 5: g(x) = lcm · ∏ P^e_P | ✅ `g_eq_oddLcm_mul_R` | ❌ | New in the paper. |
| Theorem 6: the jump rule at odd composites | ✅ `R_jump_iff` and cases | ❌ | New in the paper. |

## 2. Pros and cons

| | CRT.lean | Mathlib |
|---|---|---|
| **Dependencies** | ✅ None: one file, core Lean only. | ❌ Needs the whole library, a Lake project and a large download of compiled files. |
| **Checking time** | ✅ About 4 seconds. | ❌ Minutes to set up; imports take seconds to load. |
| **Matches the paper** | ✅ Section by section, including the counting proof and Theorems 5 and 6. | ❌ General results only; the paper's own statements would still need writing. |
| **Readability** | ✅ Elementary definitions you can read from top to bottom. | 🟡 Very general and abstract; harder for a newcomer to follow. |
| **Generality** | ❌ Natural numbers, integers and `Fin` only. | ✅ Any commutative ring, ideals, indexed families. |
| **Works with other Lean code** | ❌ Own `Prime`, `v`, `prod`, `FinRingIso`: other developments can't use them directly. | ✅ Standard types (`ZMod`, `Nat.Prime`, `RingEquiv`) that everything else builds on. |
| **Size of the supporting library** | ❌ Only the lemmas this paper needs. | ✅ Thousands of lemmas, `simp` sets and tactics (`ring`, `norm_num`, `decide`). |
| **Review** | ❌ Checked by Lean only; not reviewed by other people. | ✅ Reviewed by maintainers before merging. |
| **Upkeep** | ❌ Pinned to Lean 4.36.0 (recorded in `lean-toolchain`). `grind` steps and lemma names may break on later releases. | ✅ Updated for each new Lean release by the community. |
| **Citability of the results** | ✅ Theorems 5 and 6 exist only here. | — |

## 3. What is still missing

Ordered by how useful each would be, with an estimate of the work involved.

1. ~~**A `lean-toolchain` file (small).**~~ Done: the repository's `lean-toolchain` pins
   `leanprover/lean4:v4.36.0`, so `elan` reproduces the check exactly.
2. ~~**Bundled n-moduli isomorphism (small to moderate).**~~ Done: `crtPiIso` packages
   ℤ/M ≅ Π i, ℤ/mᵢ as one object, in Mathlib's form.
3. ~~**Units and Euler's totient (moderate).**~~ Done: `crtIso_units` matches units of ℤ/ab
   with pairs of units, and `totient_mul` proves φ(ab) = φ(a)·φ(b) by the paper's counting.
   A bundled group isomorphism of the units, rather than an iff, would still be a small
   further step.
4. ~~**CRT for n moduli that are not pairwise coprime (moderate).**~~ Done:
   `crt_general_list` proves a system is solvable exactly when every two congruences agree
   modulo the gcd of their moduli, with the solution unique modulo the lcm.
5. **A Mathlib bridge (moderate, but needs Mathlib).** Written, not yet compiled:
   `bridge/MathlibBridge.lean` proves that `Prime`, `v`, `prod`, `totient`, `crt` and `crtIso`
   agree with `Nat.Prime`, `padicValNat`, `List.prod`, `Nat.totient`, `Nat.chineseRemainder`
   and `ZMod.chineseRemainder`, that `g(2k+1) = (2k+1)‼`, and restates Theorems 5 and 6 with
   `Nat.Prime`. It still has to be built against Mathlib v4.36.0 (`lake build` in `bridge/`)
   and any Mathlib names that are off fixed. Theorem 5 is restated there with `Finset`
   products, `Finset.lcm` and `Nat.Prime` (`theorem5`).
6. **Contributing Theorems 5 and 6 to Mathlib (large).** These results are new. Restated for
   `Nat.doubleFactorial`, `Nat.factorization` and `Finset.lcm`, they could be proposed to
   Mathlib, which would also give them outside review.
7. **CRT in general commutative rings (large).** This needs ideals and quotient rings, which
   core Lean does not have. It is only realistic with Mathlib, so it is out of scope for a
   dependency-free file.

Nothing in the paper itself is missing: every theorem and numerical claim in it is proved in
`CRT.lean`. The items above go beyond the paper.
