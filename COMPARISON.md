# CRT.lean compared with Mathlib

This compares the repository's Lean files with Mathlib, Lean's community mathematics library,
at version v4.36.0 (December 2026). Every Mathlib name below was checked with Lean against
that version, using the bridge project's copy of Mathlib.

- **`CRT.lean`**: core Lean 4.36.0, no Mathlib. 3,728 lines, 245 theorems, 47 definitions.
  It checks in about 4 seconds with `lean CRT.lean`, with no `sorry` and only the standard
  axioms (`propext`, `Quot.sound`, `Classical.choice`).
- **`bridge/MathlibBridge.lean`**: imports Mathlib and `CRT.lean`. 495 lines, 41 theorems,
  2 examples and 1 definition. It shows that CRT.lean's definitions agree with Mathlib's, and
  restates Theorems 5 and 6 in Mathlib terms, and proves from Mathlib's Bertrand's postulate
  that a prime is always waiting to enter the ratio of Theorem 8. It compiles against Mathlib v4.36.0
  (`lake build` in `bridge/`), with no `sorry` and only the standard axioms.
- **`scripts/`**: Python versions of all 47 definitions and computational checks of all
  245 theorems (`python scripts/verify_all.py`), and of the 41 theorems of the bridge and
  the 30 of the Mathlib contribution. Mathlib has nothing comparable for these
  results; the checks are a convenience, not proofs.

Legend: ✅ proved (in the bridge column: a bridge theorem compiled against Mathlib) ·
🟡 partly, or in a different form · ❌ not present · — no bridge theorem needed or written

## 1. Coverage, topic by topic

| Topic | CRT.lean | Mathlib v4.36.0 | Bridge to Mathlib | Notes |
|---|---|---|---|---|
| Bézout's identity | ✅ `bezout`, `xgcd_spec` | ✅ `Nat.gcd_eq_gcd_ab`, `Nat.xgcd` | — | Equivalent. |
| CRT, two coprime moduli: uniqueness | ✅ `crt_unique` | ✅ `Nat.modEq_and_modEq_iff_modEq_mul` | — | Equivalent. |
| CRT, two coprime moduli: existence | ✅ `crt_exists` (idempotents), `crt_exists_by_counting` (the paper's counting proof) | ✅ `Nat.chineseRemainder` | — | CRT.lean also has the paper's own counting argument. |
| Computable solution k | ✅ `crt`, with correctness, bound and uniqueness | ✅ `Nat.chineseRemainder` (computable) | ✅ `crt_eq_chineseRemainder` | Equivalent. |
| CRT for any two moduli (r ≡ s mod gcd) | ✅ `crt_general` | ✅ `Nat.chineseRemainder'`, `Nat.chineseRemainder'_lt_lcm` | ✅ `chineseRemainder'_solves` | Equivalent. |
| CRT for n moduli, not necessarily coprime | ✅ `crt_general_list` (systems as lists of pairs); families: `crt_general_fin` | ❌ only two moduli (`Nat.chineseRemainder'`); nothing for n found | ✅ `crt_general_modEq` (in `Nat.ModEq` terms) | **Beyond Mathlib.** Needs gcd(m, lcm(…)) divisibility, proved here one prime power at a time. Rewritten for Mathlib as `Nat.exists_modEq_list_iff` (see §4). |
| n pairwise coprime moduli | ✅ `crtList_unique`, `crtList_exists`, `crtList`; families `Fin k → ℕ`: `crtFin` | ✅ `Nat.chineseRemainderOfList`, `Nat.chineseRemainderOfFinset`, `…_lt_prod`, `…_modEq_unique` | ✅ `crtList_eq_chineseRemainderOfList` | Same value. Mathlib indexes by any type; CRT.lean by lists and `Fin k`. |
| CRT for integers | ✅ `crt_int_unique`, `crt_int_exists`; nonzero integer moduli `crt_int_moduli`; n coprime moduli `crtListInt_exists`, `crtListInt_unique` | 🟡 uniqueness `Int.modEq_and_modEq_iff_modEq_mul` (integer moduli); no integer solution function | ✅ `crt_int_modEq`, `crtListInt_modEq`, `crtListInt_modEq_unique` (in `[ZMOD m]` terms) | CRT.lean states existence for integer moduli directly; Mathlib gets it through `ZMod` or `Nat`. |
| Ring isomorphism ℤ/ab ≅ ℤ/a × ℤ/b | ✅ `crtIso : FinRingIso (a*b) a b` | ✅ `ZMod.chineseRemainder : ZMod (m*n) ≃+* ZMod m × ZMod n` | ✅ `crtIso_eq_chineseRemainder` | CRT.lean's is its own structure on `Fin`, not Mathlib's `RingEquiv`. |
| Ring isomorphism for n moduli | ✅ `crtPiIso : FinPiRingIso M ms`; also `crtList_ring_iso` on lists | ✅ `ZMod.prodEquivPi : ZMod (∏ i, a i) ≃+* Π i, ZMod (a i)` | ✅ `crtPiIso_eq_prodEquivPi` | Same shape; Mathlib's takes any finite index type. |
| CRT in general commutative rings (ideals) | ❌ | ✅ `Ideal.quotientInfRingEquivPiQuotient` | — | Covers polynomials, Gaussian integers and more. |
| Units: (ℤ/ab)× ≅ (ℤ/a)× × (ℤ/b)× | ✅ `crtUnitsIso : FinUnitsIso (a*b) a b` on `UnitsMod n`; `unit_iff_coprime`, `UnitsMod.inv_exists` | ✅ from `ZMod.chineseRemainder` with `Units.mapEquiv`, `MulEquiv.prodUnits`; `ZMod.isUnit_iff_coprime` | ✅ `crtUnitsIso_eq_prodUnits`, `unitsMod_iff_isUnit` | Mathlib has no single name for this isomorphism; it is assembled from the pieces. |
| Euler's totient, φ(ab) = φ(a)φ(b) | ✅ `totient`, `totient_mul` | ✅ `Nat.totient`, `Nat.totient_mul`, `ZMod.card_units_eq_totient` | ✅ `totient_eq` | CRT.lean's proof uses the paper's counting. |
| Primes, Euclid's lemma | ✅ own `Prime`, `Prime.dvd_mul` | ✅ `Nat.Prime`, `Nat.Prime.dvd_mul` | ✅ `prime_iff` | |
| Exponent of p in n | ✅ own `v` with its main lemmas | ✅ `multiplicity`, `padicValNat`, `Nat.factorization` | ✅ `v_eq_multiplicity`, `v_eq_padicValNat` | Mathlib is moving `padicValNat` lemmas to `multiplicity` (deprecations dated 2026-10-28). |
| Fundamental theorem of arithmetic | ✅ `fundamental_theorem_of_arithmetic`, `factorisation_unique` | ✅ `Nat.primeFactorsList`, `Nat.primeFactorsList_unique` | ✅ `perm_primeFactorsList`, `prod_eq` | Equivalent content. |
| Digit grid, unpairing formulas, digitwise recovery, lcm ≥ 10 criterion | ✅ | ❌ | — | Specific to the paper. |
| 2 and 3 as the only consecutive sum-and-product pair | ✅ `sum_prod_consecutive_unique` | ❌ | — | Specific to the paper. |
| Odd product g(x), x! = 2^⌊x/2⌋·⌊x/2⌋!·g(x) | ✅ `fact_split`, `g_odd_formula`, `g_even_formula` | 🟡 `Nat.doubleFactorial`, `Nat.doubleFactorial_add_two` | ✅ `g_odd_eq_doubleFactorial`, `oddProd_eq_doubleFactorial`, `g_eq_prod_odd` | Mathlib has double factorials but not this split. |
| Theorem 5: g(x) = lcm · ∏ P^e_P | ✅ `g_eq_oddLcm_mul_R` | ❌ nothing relating double factorials to the lcm | ✅ `theorem5`, `theorem5'` (Finset products, `Finset.lcm`, `Nat.Prime`) | **New in the paper.** Rewritten for Mathlib as `Nat.prod_filter_odd_eq_lcm_mul_oddProdLcmRatio` (see §4). |
| Theorem 6: the jump rule at odd composites | ✅ `R_jump_iff`, `R_jump_prime`, `R_jump_prime_pow`, `R_jump_not_prime_pow` | ❌ | ✅ `theorem6`, `R_jump_iff_natPrime` | **New in the paper.** Rewritten for Mathlib as `Nat.oddProdLcmRatio_succ_ne_iff` (see §4). |
| Theorem 7 (Appendix D): an odd prime `P` divides the ratio iff `x ≥ 3P`, so new primes enter only at `3P` | ✅ `prime_enters_ratio` (from `prime_dvd_R_iff`, `prime_enters_R`, `R_new_prime`) | ❌ | — | **New in the paper.** Rewritten for Mathlib as `Nat.Prime.dvd_oddProdLcmRatio_iff` (see §4). |
| Theorem 8 (Appendix D): `R(x)` has π_odd(⌊x/3⌋) distinct primes, the prime staircase | ✅ `primeCountR_eq`, `oddPrimeCount`, `primeCountR` | ❌ | — | **New in the paper.** Rewritten for Mathlib as `Nat.primeFactors_oddProdLcmRatio` (see §4). |
| Theorem 9 (Appendix D), the vertical gap: the primes in (x/3, x] wait, and the first prime above x/3 enters next, at three times itself | ✅ `oddPrimeCount_eq_primeCountR_add_waiting`, `next_prime_enters`; "a prime always waits" checked for x < 10⁴ (`waiting_prime_check`), "the next entry comes before 1.25·P" for P < 2000 (`next_entry_soon_check`) | 🟡 Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`); nothing about the ratio | ✅ `exists_waiting_prime`, `waitingCount_pos`, `primeCountR_lt_oddPrimeCount`: a prime always waits, for every `x ≥ 3` | **New in the paper.** Rewritten for Mathlib as `Nat.card_filter_prime_odd_eq`, `Nat.primeFactors_oddProdLcmRatio_three_mul`, `Nat.exists_prime_odd_div_three_lt_le` (see §4). The 1.25·P bound for all P would need Nagura's theorem, which Mathlib lacks. |
| Higher staircases: `P^j` divides the ratio iff `x ≥ (2j+1)P` when `2j+1 ≤ 3P`; `P²` enters at `5P`, `P³` at `7P`; the number of primes with `p^j \| R(x)` is π_odd(⌊x/(2j+1)⌋) for `1 ≤ j ≤ 4` | ✅ `pow_dvd_R_iff`, `pow_dvd_R_iff_le_e`, `sq_dvd_R_iff`, `cube_dvd_R_iff`, `primeCountRPow_eq`, `staircase5_eq`, `staircase7_eq` | ❌ | — | **New in the paper's terms.** Extends Theorems 7 and 8 from `3P` to `5P`, `7P`, `9P`. Rewritten for Mathlib as `Nat.Prime.pow_dvd_oddProdLcmRatio_iff` and `Nat.filter_prime_odd_pow_dvd_oddProdLcmRatio` (see §4). |
| Corollary D1, how long each power stays: the exponent of `P` in the ratio is exactly `j` for `(2j+1)P ≤ x < (2j+3)P` when `2j+3 ≤ 3P`, so each power lasts `P` odd numbers | ✅ `e_eq_of_plateau`, `e_plateau_odd`, `e_plateau_examples` | ❌ | — | **New in the paper's terms.** Follows from Theorem 10. Rewritten for Mathlib as `Nat.Prime.factorization_oddProdLcmRatio_eq` (see §4). |
| Corollary of Theorem 5: N + g(N) ≡ N modulo the lcm of the odd numbers up to N, and so modulo every odd m ≤ N | ✅ `add_g_mod_oddLcm`, `add_g_mod_odd` | 🟡 `Nat.add_mul_mod_self_left` and divisibility lemmas; no `g` | — | **New in the paper's terms.** Adding `g(N)` keeps every odd CRT remainder of `N`. |
| Many moduli and the reciprocal form: N + g(x) ≡ N modulo m₁⋯mₖ for pairwise coprime odd mᵢ ≤ x, so m₁⋯mₖ divides g(x); divided by the product, N/M = Σ rᵢuᵢ/mᵢ − k | ✅ `add_g_mod_prod`, `prod_dvd_g`, `add_g_mod_odd_le`, `add_g_mod_prod_example` | 🟡 `Nat.Coprime.mul_dvd_of_dvd_of_dvd`, `Finset.prod_dvd_of_coprime`; the CRT idempotents, but no `g` and no reciprocal form | — | **New in the paper's terms.** Adding `g(x)` keeps the remainder modulo a whole product of moduli. |
| Sum over product: for coprime a, b ≥ 2, N = a + b iff N has the swapped remainders (b mod a, a mod b) and N < ab; for coprime odd a, b ≤ x, iff g(x)/a + g(x)/b = N · g(x)/(ab) | ✅ `eq_add_iff_swapped`, `add_lt_mul_of_coprime`, `eq_add_iff_g`, `g_pos`, `oddProd_pos`, `eq_add_examples` | 🟡 `Nat.ModEq` and `Nat.chineseRemainder` give the uniqueness; no swapped-pair or `g(x)` form | — | **New in the paper's terms.** Exact restatements of Goldbach's `N = P₁ + P₂`, not a proof. |
| Three numbers: for pairwise coprime a, b, c ≥ 2, N = a + b + c iff N ≡ b + c (mod a), N ≡ a + c (mod b), N ≡ a + b (mod c) and N < abc; consecutive triples give 1/a + 1/b + 1/c − (a + b + c − 1)/(abc) = 3/c | ✅ `eq_add3_iff_swapped`, `add3_lt_mul3`, `consecutive_triple`, `eq_add3_examples` | 🟡 `Nat.chineseRemainderOfList` gives the uniqueness; no swapped-sum form. Helfgott's ternary Goldbach theorem is not in Mathlib | — | **New in the paper's terms.** Restates the three-prime (weak) Goldbach statement, true by Helfgott (2013), not formalised. |

In short: every result Mathlib has in this area is matched in CRT.lean, except the CRT for
general rings, and every CRT result is now linked by a checked bridge theorem. Six results go
beyond Mathlib: Theorems 5 to 9, and the CRT for n moduli that are not pairwise coprime.
Theorems 5 and 6 and the non-coprime CRT have been rewritten as proposed Mathlib additions, not
yet submitted (see §4); Theorems 7 to 9 have not.

## 2. Theorems 5 and 6 in the bridge

Both are stated in the bridge using only Mathlib's vocabulary, so a Mathlib user can apply
them without learning CRT.lean's definitions:

- **`theorem5`**: `∏ k ∈ (range (x+1)).filter Odd, k = ((range (x+1)).filter Odd).lcm id *
  ∏ p ∈ (range (x+1)).filter (fun p => p.Prime ∧ p % 2 = 1), p ^ (∑ i ∈ range x,
  ((x / p^(i+1) + 1) / 2 - 1))`.
- **`ratio x`**: the product on the right, as a definition. `theorem5'` states Theorem 5 as
  `∏ odd k ≤ x = lcm · ratio x`.
- **`theorem6`**: `ratio (x+1) ≠ ratio x ↔ Odd (x+1) ∧ 1 < x+1 ∧ ¬ (x+1).Prime`, which says
  the ratio changes exactly at the odd composite numbers.

The proofs are all in `CRT.lean`; the bridge only translates the statements.

## 3. Pros and cons

| | CRT.lean | Mathlib |
|---|---|---|
| **Dependencies** | ✅ None: one file, core Lean only. | ❌ The whole library: a Lake project, several GB of prebuilt files, and several minutes for the first build. |
| **Checking time** | ✅ About 4 seconds. | ❌ The bridge takes 1–2 minutes to check, most of it loading Mathlib. |
| **Matches the paper** | ✅ Section by section, including the counting proof and Theorems 5 to 9. | ❌ General results only; the paper's own statements would still need writing. |
| **Readability** | ✅ Elementary definitions you can read from top to bottom. | 🟡 Very general and abstract; harder for a newcomer to follow. |
| **Generality** | ❌ Natural numbers, integers, lists and `Fin` only. | ✅ Any commutative ring, ideals, any finite index type. |
| **Works with other Lean code** | 🟡 Own `Prime`, `v`, `prod`, `FinRingIso`, `FinPiRingIso`, `FinUnitsIso`; the bridge translates them to Mathlib's. | ✅ Standard types (`ZMod`, `Nat.Prime`, `RingEquiv`) that everything else builds on. |
| **Size of the supporting library** | ❌ Only the lemmas this paper needs. | ✅ Thousands of lemmas, `simp` sets and tactics (`ring`, `norm_num`, `decide`). |
| **Stability** | ✅ Nothing outside the file can change under it. | ❌ Names change between versions: compiling the bridge needed six fixes, e.g. `Finset.range_succ` is now `Finset.range_add_one` and `padicValNat` lemmas moved to `multiplicity`. |
| **Review** | ❌ Checked by Lean only; not reviewed by other people. | ✅ Reviewed by maintainers before merging. |
| **Upkeep** | ❌ Pinned to Lean 4.36.0 (in `lean-toolchain`); `grind` steps may break on later releases. | ✅ Updated for each new Lean release by the community. |
| **Computation** | ✅ `crt`, `crtList`, `g`, `R`, `totient` evaluate in the kernel (`decide`); Python versions in `scripts/`. | 🟡 `Nat.chineseRemainder` computes, but much is noncomputable (`ZMod.prodEquivPi` is). |
| **Citability of the results** | ✅ Theorems 5 to 9, and the non-coprime n-moduli CRT, exist only here. | — |

## 4. What is still missing

Ordered by how useful each would be, with an estimate of the work involved.

**Needs Mathlib**

1. **Contribute Theorems 5 to 9 and the non-coprime n-moduli CRT to Mathlib (in
   preparation).** These results are not in Mathlib. They have been rewritten as two
   proposed additions, with new proofs in Mathlib's style (Mathlib cannot import `CRT.lean`):
   - `Data/Nat/ChineseRemainderGeneral.lean`: `Nat.exists_modEq_list_iff` and
     `Nat.exists_modEq_finset_iff` (a system has a solution iff its congruences agree pairwise
     modulo the gcd of their moduli), with `Nat.gcd_lcm_distrib_left` and
     `Nat.lcm_gcd_distrib_left` added to `Data/Nat/Factorization/Basic.lean`.
   - `NumberTheory/OddProductLcm.lean`: Theorem 5 as
     `Nat.prod_filter_odd_eq_lcm_mul_oddProdLcmRatio` (and for `(2n+1)‼`), proved from
     Legendre's formula and prime factorizations; Theorem 6 as `Nat.oddProdLcmRatio_succ_ne_iff`;
     Theorem 7 as `Nat.Prime.dvd_oddProdLcmRatio_iff`; Theorem 8 as
     `Nat.primeFactors_oddProdLcmRatio`; and Theorem 9 as `Nat.card_filter_prime_odd_eq`,
     `Nat.primeFactors_oddProdLcmRatio_three_mul` and, from Mathlib's Bertrand's postulate,
     `Nat.exists_prime_odd_div_three_lt_le` and `Nat.card_primeFactors_oddProdLcmRatio_lt`;
     Theorem 10 as `Nat.Prime.pow_dvd_oddProdLcmRatio_iff` and
     `Nat.filter_prime_odd_pow_dvd_oddProdLcmRatio`; and Corollary D1 as
     `Nat.Prime.factorization_oddProdLcmRatio_eq`.

   Both build against current Mathlib `master` and pass its linters, with no `sorry` and only the
   standard axioms. They have **not yet been submitted**; once they are, Mathlib's review would
   give these results outside review, and acceptance is up to its maintainers.
2. **CRT in general commutative rings (large).** This needs ideals and quotient rings, which
   core Lean does not have, so it is out of scope for a dependency-free file.

**Possible in core Lean**

Nothing left. Families over an arbitrary finite type, as in Mathlib, need Mathlib's
`Fintype`; CRT.lean covers lists and families indexed by `Fin k`.

Done since the first comparison: the `lean-toolchain` file; uniqueness of prime
factorisation; the bundled n-moduli isomorphism (`crtPiIso`); units and Euler's totient;
units as one group isomorphism (`crtUnitsIso`); CRT for n moduli that are not pairwise
coprime; families indexed by `Fin k`; integer moduli; Python computational checks; and the
Mathlib bridge, now compiled against Mathlib v4.36.0, with Theorems 5 and 6 and bridge
theorems for `crtPiIso`, `crtUnitsIso`, `crt_general_list`, `crtList` and the integer CRT;
Theorems 7 and 8 (Appendix D) with the prime staircase; and Theorem 9, the vertical gap between the
staircases, with "a prime always waits" proved for every `x` in the bridge from Bertrand's postulate.

Nothing in the paper itself is missing: every theorem and numerical claim in it is proved in
`CRT.lean`. The items above go beyond the paper.
