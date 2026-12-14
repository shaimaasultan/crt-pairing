# CRT.lean compared with Mathlib

This compares the repository's Lean files with Mathlib, Lean's community mathematics library,
as of December 2026.

- **`CRT.lean`**: core Lean 4.36.0, no Mathlib. 2,992 lines, 202 theorems, 43 definitions.
  It checks in about 4 seconds with `lean CRT.lean`, with no `sorry` and only the standard
  axioms (`propext`, `Quot.sound`, `Classical.choice`).
- **`bridge/MathlibBridge.lean`**: imports Mathlib and `CRT.lean`. 245 lines, 21 theorems and
  1 example. It shows that CRT.lean's definitions agree with Mathlib's, and restates
  Theorems 5 and 6 in Mathlib terms. ⚠ **Not yet compiled**: it was written without a local
  copy of Mathlib, so some Mathlib names may need fixing.

Mathlib names below are given from memory to show where the matching result lives. Check
them against the current Mathlib documentation before citing them.

Legend: ✅ proved · 🟡 partly, or in a different form · ❌ not present · ⚠ written, not yet compiled

## 1. Coverage, topic by topic

| Topic | CRT.lean | Mathlib | Bridge to Mathlib | Notes |
|---|---|---|---|---|
| Bézout's identity | ✅ `bezout`, `xgcd_spec` | ✅ `Nat.gcd_eq_gcd_ab`, `Nat.xgcd` | — | Equivalent. |
| CRT, two coprime moduli: uniqueness | ✅ `crt_unique` | ✅ via `Nat.ModEq` lemmas | — | Equivalent. |
| CRT, two coprime moduli: existence | ✅ `crt_exists` (idempotents), `crt_exists_by_counting` (the paper's counting proof) | ✅ `Nat.chineseRemainder` | — | CRT.lean also has the paper's own counting argument. |
| Computable solution k | ✅ `crt`, with correctness, bound and uniqueness | ✅ `Nat.chineseRemainder` (computable) | ⚠ `crt_eq_chineseRemainder` | Equivalent. |
| CRT for any two moduli (r ≡ s mod gcd) | ✅ `crt_general` | ✅ `Nat.chineseRemainder'` | — | Equivalent. |
| CRT for n moduli, not necessarily coprime | ✅ `crt_general_list` (systems as lists of pairs) | 🟡 not, as far as I know, as one ready-made theorem for natural numbers | ❌ not yet translated | Needs gcd(m, lcm(…)) divisibility, proved here one prime power at a time. |
| CRT for integers | ✅ `crt_int_unique`, `crt_int_exists`; any nonzero integer moduli `crt_int_moduli`; n coprime moduli `crtListInt_exists`, `crtListInt_unique` | ✅ `Int.ModEq` lemmas, `Int` versions | — | The non-coprime n-moduli theorem is for natural numbers only. |
| n pairwise coprime moduli | ✅ `crtList_unique`, `crtList_exists`, `crtList`; families `Fin k → ℕ`: `crtFin`, `crt_general_fin` | ✅ `Nat.chineseRemainderOfList`, `…OfFinset` | — | CRT.lean indexes families by `Fin k`; Mathlib allows any finite type, which needs its `Fintype`. |
| Ring isomorphism ℤ/ab ≅ ℤ/a × ℤ/b | ✅ `crtIso : FinRingIso (a*b) a b` | ✅ `ZMod.chineseRemainder : ZMod (m*n) ≃+* ZMod m × ZMod n` | ⚠ `crtIso_eq_chineseRemainder` | CRT.lean's is its own structure on `Fin`, not Mathlib's `RingEquiv`. |
| Ring isomorphism for n moduli | ✅ `crtPiIso : FinPiRingIso M ms`, from `Fin M` to `Π i, Fin mᵢ`; also `crtList_ring_iso` on lists | ✅ ring isomorphism to a product indexed by a type | ❌ not yet translated | Same shape as Mathlib's; CRT.lean's is its own structure. |
| CRT in general commutative rings (ideals) | ❌ | ✅ `Ideal.quotientInfRingEquivPiQuotient` | — | Covers polynomials, Gaussian integers and more. |
| Units: (ℤ/ab)× ≅ (ℤ/a)× × (ℤ/b)× | ✅ `crtUnitsIso : FinUnitsIso (a*b) a b` on `UnitsMod n`; also `unit_iff_coprime`, `UnitsMod.inv_exists` | ✅ `(ZMod n)ˣ`; the isomorphism follows from `ZMod.chineseRemainder` with `Units.mapEquiv` and `MulEquiv.prodUnits` | ❌ not yet translated | CRT.lean's is its own structure, not Mathlib's `MulEquiv` on `(ZMod n)ˣ`. |
| Euler's totient, φ(ab) = φ(a)φ(b) | ✅ `totient`, `totient_mul` | ✅ `Nat.totient`, `Nat.totient_mul` | ⚠ `totient_eq` | CRT.lean's proof uses the paper's counting. |
| Primes, Euclid's lemma | ✅ own `Prime`, `Prime.dvd_mul` | ✅ `Nat.Prime`, `Nat.Prime.dvd_mul` | ⚠ `prime_iff` | |
| Exponent of p in n | ✅ own `v` with its main lemmas | ✅ `padicValNat`, `Nat.factorization` | ⚠ `v_eq_padicValNat` | Mathlib's API is far larger. |
| Fundamental theorem of arithmetic | ✅ `fundamental_theorem_of_arithmetic`, `factorisation_unique` | ✅ `Nat.primeFactorsList`, `Nat.primeFactorsList_unique` | ⚠ `perm_primeFactorsList`, `prod_eq` | Equivalent content. |
| Digit grid, unpairing formulas, digitwise recovery, lcm ≥ 10 criterion | ✅ | ❌ | — | Specific to the paper. |
| 2 and 3 as the only consecutive sum-and-product pair | ✅ `sum_prod_consecutive_unique` | ❌ | — | Specific to the paper. |
| Odd product g(x), x! = 2^⌊x/2⌋·⌊x/2⌋!·g(x) | ✅ `fact_split`, `g_odd_formula`, `g_even_formula` | 🟡 `Nat.doubleFactorial` and its lemmas | ⚠ `g_odd_eq_doubleFactorial`, `g_eq_prod_odd` | Mathlib has double factorials but not this exact split. |
| Theorem 5: g(x) = lcm · ∏ P^e_P | ✅ `g_eq_oddLcm_mul_R` | ❌ | ⚠ `theorem5`, `theorem5'` (Finset products, `Finset.lcm`, `Nat.Prime`) | New in the paper. |
| Theorem 6: the jump rule at odd composites | ✅ `R_jump_iff` and its cases | ❌ | ⚠ `theorem6` (ratio, `Odd`, `Nat.Prime`), `R_jump_iff_natPrime` | New in the paper. |

## 2. Theorems 5 and 6 in the bridge

Both are now stated in the bridge using only Mathlib's vocabulary, so a Mathlib user can apply
them without learning CRT.lean's definitions:

- **`theorem5`**: `∏ k ∈ (range (x+1)).filter Odd, k = ((range (x+1)).filter Odd).lcm id *
  ∏ p ∈ (range (x+1)).filter (fun p => p.Prime ∧ p % 2 = 1), p ^ (∑ i ∈ range x,
  ((x / p^(i+1) + 1) / 2 - 1))`.
- **`ratio x`**: the product on the right, as a definition. `theorem5'` states Theorem 5 as
  `∏ odd k ≤ x = lcm · ratio x`.
- **`theorem6`**: `ratio (x+1) ≠ ratio x ↔ Odd (x+1) ∧ 1 < x+1 ∧ ¬ (x+1).Prime`, which says
  the ratio changes exactly at the odd composite numbers.

So nothing more is needed for Theorem 6 beyond what Theorem 5 needed: once the bridge
compiles, both are available in Mathlib form. The proofs are all in `CRT.lean`; the bridge
only translates the statements.

## 3. Pros and cons

| | CRT.lean | Mathlib |
|---|---|---|
| **Dependencies** | ✅ None: one file, core Lean only. | ❌ Needs the whole library, a Lake project and a large download of compiled files. |
| **Checking time** | ✅ About 4 seconds. | ❌ Minutes to set up; imports take seconds to load. |
| **Matches the paper** | ✅ Section by section, including the counting proof and Theorems 5 and 6. | ❌ General results only; the paper's own statements would still need writing. |
| **Readability** | ✅ Elementary definitions you can read from top to bottom. | 🟡 Very general and abstract; harder for a newcomer to follow. |
| **Generality** | ❌ Natural numbers, integers and `Fin` only. | ✅ Any commutative ring, ideals, indexed families. |
| **Works with other Lean code** | 🟡 Own `Prime`, `v`, `prod`, `FinRingIso`, `FinPiRingIso`, `FinUnitsIso`; the bridge translates most of them to Mathlib's, once compiled. | ✅ Standard types (`ZMod`, `Nat.Prime`, `RingEquiv`) that everything else builds on. |
| **Size of the supporting library** | ❌ Only the lemmas this paper needs. | ✅ Thousands of lemmas, `simp` sets and tactics (`ring`, `norm_num`, `decide`). |
| **Review** | ❌ Checked by Lean only; not reviewed by other people. | ✅ Reviewed by maintainers before merging. |
| **Upkeep** | ❌ Pinned to Lean 4.36.0 (recorded in `lean-toolchain`). `grind` steps and lemma names may break on later releases. | ✅ Updated for each new Lean release by the community. |
| **Citability of the results** | ✅ Theorems 5 and 6 exist only here. | — |

## 4. What is still missing

Ordered by how useful each would be, with an estimate of the work involved.

**Needs Mathlib**

1. **Compile the bridge (small).** `bridge/MathlibBridge.lean` has to be built against
   Mathlib v4.36.0 (`lake exe cache get` then `lake build` in `bridge/`, several GB), and any
   Mathlib names that are off fixed. Until then, the bridge column above is ⚠. The proofs most
   likely to need fixes are `crtIso_eq_chineseRemainder`, `totient_eq`, `g_eq_prod_odd` and
   `oddLcm_eq`.
2. **Translate the newer results in the bridge (small to moderate).** `crtPiIso`,
   `crtUnitsIso` and `crt_general_list` have no bridge theorem yet. Each would show agreement
   with Mathlib's n-moduli ring isomorphism, `(ZMod n)ˣ`, and Mathlib's congruence lemmas.
   This is best done after item 1, so the bridge can be checked as it grows.
3. **Contribute Theorems 5 and 6 to Mathlib (large).** These results are new. The bridge
   already states them in Mathlib's terms; a contribution would move the proofs into Mathlib's
   style and conventions, which would also give them outside review.
4. **CRT in general commutative rings (large).** This needs ideals and quotient rings, which
   core Lean does not have, so it is out of scope for a dependency-free file.

**Possible in core Lean**

Nothing left: both optional items from the previous comparison are done. The n-moduli
theorems now also take families `m : Fin k → ℕ` (`crtFin`, `crt_general_fin`), and
Theorem 2 holds for any nonzero integer moduli (`crt_int_moduli`) and for n pairwise coprime
moduli with integer remainders (`crtListInt_exists`, `crtListInt_unique`). Families over an
arbitrary finite type, as in Mathlib, need Mathlib's `Fintype`.

Done since the first comparison: the `lean-toolchain` file; families indexed by `Fin k` and integer moduli; the bundled n-moduli
isomorphism (`crtPiIso`); units and Euler's totient (`totient_mul`); units as one group
isomorphism (`crtUnitsIso`); CRT for n moduli that are not pairwise coprime
(`crt_general_list`); and the Mathlib bridge, including Theorems 5 and 6 (written, not yet
compiled).

Nothing in the paper itself is missing: every theorem and numerical claim in it is proved in
`CRT.lean`. The items above go beyond the paper.
