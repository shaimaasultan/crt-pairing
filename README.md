# The Chinese Remainder Theorem: The Pairing Behind the Combinations

A paper by Shaimaa Soltan, with a complete Lean 4 formalisation.

## Files

| File | Contents |
|---|---|
| `chinese-remainder-theorem-pairing 2.pdf` | The original paper (10 pages). |
| `chinese-remainder-theorem-pairing 3.pdf` | The current version (87 pages): adds Section 13 (the odd product and the jump rule), Appendix B (the full Lean file), Appendix C (the Mathlib contributions), Appendix D (where primes enter the ratio: Theorems 7, 8, 9 and 10, with the prime-staircase figure, the 5P and 7P staircases, and Corollary D1: each power of P stays for P odd steps) and Appendix E (adding the odd product, sum over product, and exact restatements of Goldbach's statement). |
| `CRT.lean` | Lean 4 formalisation of every theorem in the paper. |
| `lean-toolchain` | The Lean version the proofs are checked with (4.36.0). |
| `bridge/` | `MathlibBridge.lean` and its Lake setup: shows CRT.lean's definitions agree with Mathlib's. `RatioPsi.lean` links Theorem 5's ratio to Chebyshev's ψ. Compiles against Mathlib v4.36.0 (see below). |
| `COMPARISON.md` | How `CRT.lean` compares with Mathlib: coverage, pros and cons, and what is still missing. |
| `interactive/prime-staircase.html` | An interactive version of the Appendix D figure: move *x* and watch each prime arrive at *P* and enter the ratio at 3*P*. Self-contained; open it in a browser. |
| `paper/` | The sources of the paper's appendices (B to E) and `build_paper.py`, which rebuilds the PDF from them ([paper/README.md](paper/README.md)). |
| `scripts/` | Python versions of all 47 definitions and computational checks of all 245 theorems of CRT.lean, the 41 of the Mathlib bridge, the 12 of the ratio–ψ link and the 30 of the Mathlib contribution, with usage notes and examples ([scripts/README.md](scripts/README.md)). |

## Checking the proofs

`CRT.lean` uses only the core Lean library (no Mathlib). The `lean-toolchain` file pins Lean 4.36.0, so with [elan](https://github.com/leanprover/elan) installed, running this in the repository folder downloads that version if needed and checks the file:

```
lean CRT.lean
```

It reports no errors or warnings, contains no `sorry`, and its theorems use only Lean's standard axioms (`propext`, `Quot.sound`, `Classical.choice`).

## Computational checks in Python

`scripts/` turns CRT.lean into Python: every definition is a documented function, and every
theorem has a check that tests it on many values. Run them all with

```powershell
python scripts/verify_all.py
```

This runs 328 theorem checks (about 2.9 million cases), 435 docstring examples, and a test
that every name is covered: the 245 theorems of CRT.lean, the 41 of the Mathlib bridge, the 12
of the ratio–ψ link, and the 30 of the Mathlib contribution. It needs only Python 3.9+. The checks test the
statements; the proofs are in the Lean file. See [scripts/README.md](scripts/README.md).

## Mathlib bridge

`bridge/MathlibBridge.lean` connects `CRT.lean` to Mathlib: `Prime` is `Nat.Prime`, `v` is
`multiplicity` and `padicValNat`, `totient` is `Nat.totient`, `crt` is `Nat.chineseRemainder`, `crtIso` agrees with
`ZMod.chineseRemainder`, `crtPiIso` with `ZMod.prodEquivPi`, `crtUnitsIso` with the units of
`ZMod.chineseRemainder`, `crtList` with `Nat.chineseRemainderOfList`, the non-coprime n-moduli CRT with `Nat.ModEq`, the integer CRT with `Int.ModEq`, `g(2k+1)` is the double factorial `(2k+1)‼`, Theorem 5 is restated with `Finset`
products, `Finset.lcm` and `Nat.Prime`, and Theorem 6 with `Nat.Prime`. It compiles against Mathlib v4.36.0 with no `sorry` and only the standard
axioms. To check it (downloads Mathlib v4.36.0 and its prebuilt cache, about 5 GB; the first
build takes several minutes):

```
cd bridge
lake exe cache get
lake build
```

`CRT.lean` does not depend on it and stays fully checked on its own.

## Contributions to Mathlib (in preparation)

These results are not in Mathlib, and they have been rewritten as proposed additions to it:

- **CRT for moduli that are not pairwise coprime.** A system `k ≡ aᵢ [MOD sᵢ]` has a solution if
  and only if any two of its congruences agree modulo the gcd of their moduli
  (`Nat.exists_modEq_list_iff`, `Nat.exists_modEq_finset_iff`), with the lemma that gcd
  distributes over lcm (`Nat.gcd_lcm_distrib_left`).
- **Theorems 5 and 6.** The product of the odd numbers up to `x` is their lcm times an explicit
  product of odd prime powers (`Nat.prod_filter_odd_eq_lcm_mul_oddProdLcmRatio`, and for
  `(2n+1)‼`), and that ratio changes exactly at odd composite numbers
  (`Nat.oddProdLcmRatio_succ_ne_iff`).
- **Theorems 7, 8 and 9.** An odd prime `p` divides the ratio exactly when `3p ≤ x`
  (`Nat.Prime.dvd_oddProdLcmRatio_iff`); its prime factors are the odd primes up to `x / 3`, and
  at `3q` exactly `q` enters (`Nat.primeFactors_oddProdLcmRatio`,
  `Nat.primeFactors_oddProdLcmRatio_three_mul`); the odd primes up to `x` are those of the ratio
  plus the waiting ones in `(x / 3, x]` (`Nat.card_filter_prime_odd_eq`), and for `x ≥ 3` one is
  always waiting, from Mathlib's Bertrand's postulate (`Nat.exists_prime_odd_div_three_lt_le`,
  `Nat.card_primeFactors_oddProdLcmRatio_lt`).
- **Theorem 10 and Corollary D1.** For an odd prime `p` and `2j + 1 ≤ 3p`, `p^j` divides the
  ratio exactly when `(2j + 1)p ≤ x` (`Nat.Prime.pow_dvd_oddProdLcmRatio_iff`), so the odd primes
  whose `j`-th power divides it are those up to `x / (2j + 1)` for `1 ≤ j ≤ 4`
  (`Nat.filter_prime_odd_pow_dvd_oddProdLcmRatio`); between `(2j + 1)p` and `(2j + 3)p` the
  exponent of `p` stays `j` (`Nat.Prime.factorization_oddProdLcmRatio_eq`).

Mathlib cannot import `CRT.lean`, so these are new proofs written in Mathlib's style rather than
copies: Theorem 5 is proved from Legendre's formula and prime factorizations, and Theorems 7–10
and Corollary D1 from its prime factorization. Both build against
current Mathlib `master` and pass its linters, with no `sorry`. They have **not yet been submitted**
to Mathlib; any pull requests will be listed here once they are open, and acceptance is up to
Mathlib's reviewers.

## What is proved

- **Theorem 1** (pairing of digits) and both unpairing formulas, `(5r₂ + 6r₅) mod 10` and `(4r₃ + 9r₄) mod 12`.
- **Theorem 2** (CRT) for all coprime `a, b`: existence, uniqueness, and a function `crt a b r s` that computes the solution via the extended Euclidean algorithm. Existence is also proved by the paper's counting argument (`crt_exists_by_counting`, via the pigeonhole principle `inj_surj`).
- **Theorem 2 for integers** (`crt_int_unique`, `crt_int_exists`, `crt_int_moduli`): the same results for any integers, negative ones included, and for any nonzero integer moduli; also for n pairwise coprime moduli (`crtListInt_exists`, `crtListInt_unique`).
- **n moduli as families** `m : Fin k → ℕ` (`crtFin`, `crt_general_fin`), in the coprime and the general case.
- **CRT for any moduli** (`crt_general`): `(r, s)` is reached exactly when `r ≡ s (mod gcd a b)`, and the solution is then unique modulo `lcm a b`. For any number of moduli (`crt_general_list`), a system is solvable exactly when every two congruences agree modulo the gcd of their moduli, and the solution is unique modulo the lcm of all of them.
- **The ring isomorphism** ℤ/ab ≅ ℤ/a × ℤ/b: the pairing map respects `+`, `×` and `1`, and `crt` is its inverse; packaged as one object, `crtIso : FinRingIso (a * b) a b`, between `Fin (a * b)` and `Fin a × Fin b`.
- **Units and Euler's totient**: `x` is invertible mod `n` iff it is coprime to `n` (`unit_iff_coprime`); `crtIso` matches units of ℤ/ab with pairs of units (`crtIso_units`), bundled as one group isomorphism (ℤ/ab)× ≅ (ℤ/a)× × (ℤ/b)× (`crtUnitsIso`); and φ(ab) = φ(a)·φ(b) for coprime `a, b` (`totient_mul`), by the same counting as Theorem 2.
- **Theorems 3 and 4**: CRT for three and for any number of pairwise coprime moduli (`crtList`), and Theorem 4 as a ring isomorphism ℤ/M ≅ ℤ/m₁ × ⋯ × ℤ/mₙ (`crtList_ring_iso`), packaged as one object, `crtPiIso : FinPiRingIso M ms`, from `Fin M` to the family of `Fin mᵢ`.
- Failure for non-coprime moduli, digitwise recovery, the `lcm ≥ 10` criterion, and the uniqueness of 2 and 3 as the consecutive sum-and-product pair.
- **Section 13**: the odd product `g(x) = 1 · 3 · 5 ⋯`, with `x! = 2^⌊x/2⌋ · ⌊x/2⌋! · g(x)`;
  **Theorem 5**, `g(x) = lcm(odd numbers ≤ x) · ∏ P^e_P(x)`;
  **Theorem 6**, the jump rule: the ratio changes exactly at the odd composite numbers, never at a prime.
- **Appendix D**, where primes enter the ratio `R(x) = g(x)/L(x)`:
  **Theorem 7** (`prime_enters_ratio`): an odd prime `P` divides `R(x)` exactly when `x ≥ 3P`. So a new
  prime does not enter the ratio at `P`, where it only joins the lcm, but at the composite `3P`; and
  every prime that newly divides the ratio is odd and enters it at three times itself
  (built from `prime_dvd_R_iff`, `prime_enters_R`, `R_new_prime`).
  **Theorem 8** (`primeCountR_eq`): `R(x)` has exactly `π_odd(⌊x/3⌋)` distinct prime factors, where
  `π_odd(n)` counts the odd primes up to `n`. This is the odd-prime staircase stretched threefold,
  stepping at 9, 15, 21, 33, … instead of 3, 5, 7, 11, … (`oddPrimeCount`, `primeCountR`); see the
  interactive figure in [`interactive/prime-staircase.html`](interactive/prime-staircase.html).
  **Theorem 9, the vertical gap**: read at the same `x`, the gap between the staircases counts the primes waiting to enter, the
  odd primes in `(x/3, x]` (`oddPrimeCount_eq_primeCountR_add_waiting`, `waitingCount`). The next prime to
  enter is the smallest odd prime `Q` above `x/3`: nothing new enters until `3Q`, and exactly `Q` enters
  there (`next_prime_enters`). Lean checks that some prime is always waiting for `3 ≤ x < 10000`
  (`waiting_prime_check`), and that for odd primes `30 < P < 2000` the next entry comes before `1.25·P`
  (`next_entry_soon_check`). The bridge proves the first for every `x ≥ 3` from Mathlib's Bertrand's
  postulate (`exists_waiting_prime`, `primeCountR_lt_oddPrimeCount`).
  **Theorem 10, the higher staircases**: each further odd multiple of `P` adds one more factor `P` to the ratio, so
  `P^j` divides `R(x)` exactly when `x ≥ (2j+1)P`, provided `2j + 1 ≤ 3P` (`pow_dvd_R_iff`): `P²`
  first divides it at `5P` and `P³` at `7P` (`sq_dvd_R_iff`, `cube_dvd_R_iff`). Counting, for
  `1 ≤ j ≤ 4` the number of primes with `p^j | R(x)` is `π_odd(⌊x/(2j+1)⌋)` (`primeCountRPow_eq`,
  `staircase5_eq`, `staircase7_eq`): staircases stepping at `5P` and `7P`, the prime staircase
  stretched five- and sevenfold. Even multiples such as `4P` change nothing (Theorem 6). For larger
  `j` small primes break the pattern: `3⁵` already divides `R(27)`, before `11·3 = 33`.
  **Corollary D1, how long each power stays**: between `(2j+1)P` and `(2j+3)P` the exponent of `P` in
  `R(x)` stands still at `j` (`e_eq_of_plateau`), so each power of `P` lasts exactly `P` odd numbers
  (`e_plateau_odd`, `e_plateau_examples`): `5` keeps the power 1 at 15, 17, 19, 21, 23 and `7` from 21 to 33.
  **Corollary of Theorem 5**: adding the odd product changes no odd remainder; see
  [Adding g(x) and the reciprocal form of the CRT](#adding-gx-and-the-reciprocal-form-of-the-crt).
- Primes, Euclid's lemma and prime factorisation, built from scratch for the above, and the **fundamental theorem of arithmetic**: every `n > 0` is a product of primes, unique up to order (`fundamental_theorem_of_arithmetic`, `factorisation_unique`).

## Adding g(x) and the reciprocal form of the CRT

Appendix E of the paper explains these results in detail, each in formal and in simple terms.

The odd product `g(x) = 1·3·5⋯x` is a multiple of every odd number up to `x`, so adding it to `N`
changes none of `N`'s odd remainders. Proved in `CRT.lean`:

- `N + g(N) ≡ N` modulo the lcm of the odd numbers up to `N` (`add_g_mod_oddLcm`, from Theorem 5),
  so modulo every odd `m ≤ N` (`add_g_mod_odd`, `add_g_mod_odd_le`).
- **Many moduli**: for pairwise coprime odd `m₁, …, mₖ ≤ x`, `N + g(x) ≡ N (mod m₁⋯mₖ)`
  (`add_g_mod_prod`, by the CRT's uniqueness `crtList_unique`), and so `m₁⋯mₖ` divides `g(x)`
  (`prod_dvd_g`).

**The reciprocal form.** Dividing the CRT formula `x ≡ Σ eᵢ rᵢ (mod M)` by `M = m₁⋯mₖ` turns each
idempotent into a simple fraction, `eᵢ / M = uᵢ / mᵢ` with `uᵢ` the inverse of `M / mᵢ` modulo `mᵢ`:

```
N / M = r₁·u₁/m₁ + … + rₖ·uₖ/mₖ − k        (k a small whole number)
```

The correction `k` is below `r₁ + … + rₖ`, not a huge multiple. Adding `g(x)` adds the whole number
`g(x)/M`, so the fractional part, which holds all of `N`'s remainders, does not change. Example with
`3, 5, 7`, `x = 15` and `N = 8` (remainders `2, 3, 1`; `u = 2, 1, 1`):

```
2·2/3 + 3·1/5 + 1·1/7 = 218/105 = 2 + 8/105
g(15) = 2027025 = 105 · 19305,   so (8 + g(15)) / 105 = 19305 + 8/105
```

(`add_g_mod_prod_example`). With two moduli this is the identity `1/a + 1/b − a/(ab) = 1/a`
and the partial-fraction form `1/(ab) = s/a + t/b` of the pairing.

These are statements about remainders: they fix `N` modulo the product, and say nothing about
writing `N` exactly as a sum of two primes (Goldbach), which stays open.

**Sum over product.** Taking the whole sum over product away leaves zero:
`1/a + 1/b − (a + b)/(ab) = 0`, as in `1/2 + 1/3 − 5/6`, `1/5 + 1/7 − 12/35` and
`1/11 + 1/13 − 24/143`. This gives two exact restatements of `N = a + b`, proved in `CRT.lean`:

- **Swapped remainders** (`eq_add_iff_swapped`): for coprime `a, b ≥ 2`, `N = a + b` exactly when
  `N ≡ b (mod a)`, `N ≡ a (mod b)` and `N < ab`. The sum is the point of the CRT grid with the
  swapped remainder pair, and it lies below `ab` (`add_lt_mul_of_coprime`), so by uniqueness it is
  the only one. Example: `12 % 5 = 2 = 7 % 5`, `12 % 7 = 5`, `12 < 35`, so `12 = 5 + 7`.
- **Common denominator `g(x)`** (`eq_add_iff_g`): for coprime odd `a, b ≤ x`,
  `N = a + b` exactly when `g(x)/a + g(x)/b = N · g(x)/(ab)`, an equation of whole numbers with
  one denominator for every pair at once. Example: `g(12) = 10395`, `2079 + 1485 = 12 · 297`.
  For equal primes, `N = 2P`, the whole-number form needs `P²` to divide `g(N)`, which by
  Theorem 7 happens only from `3P` on: `g(6) = 15` is not a multiple of `9`
  (`eq_add_examples`).

With `a, b` odd primes, each form is equivalent to Goldbach's `N = P₁ + P₂`; they restate it
exactly in the paper's terms but do not prove it.

**Three numbers.** For pairwise coprime `a, b, c ≥ 2`, `N = a + b + c` exactly when
`N ≡ b + c (mod a)`, `N ≡ a + c (mod b)`, `N ≡ a + b (mod c)` and `N < abc`
(`eq_add3_iff_swapped`, `add3_lt_mul3`); for example `15 = 3 + 5 + 7`. With three odd primes this
restates the three-prime (weak) Goldbach statement, which is true by Helfgott's 2013 proof; that
proof is analytic and is not formalised here. For consecutive triples `n+1, n+2, n+3`,
`1/a + 1/b + 1/c − (a + b + c − 1)/(abc) = 3/c`, as in `1/2 + 1/3 + 1/4 − 8/24 = 3/4`
(`consecutive_triple`, in whole-number form; `eq_add3_examples`). This holds for every `n`, so it
says nothing about primes or the jump at `3P`.

## License and citation

© 2026 Shaimaa Soltan. This work is licensed under the
[Creative Commons Attribution 4.0 International License (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/);
the full license text is in [LICENSE](LICENSE).

**Citation is required.** Any use of this work, including the paper, its results or the Lean
formalisation, must cite it:

> Shaimaa Soltan, "The Chinese Remainder Theorem: The Pairing Behind the Combinations", 2026.
> https://github.com/shaimaasultan/crt-pairing

```bibtex
@article{soltan2026crt,
  author = {Soltan, Shaimaa},
  title  = {The Chinese Remainder Theorem: The Pairing Behind the Combinations},
  year   = {2026},
  month  = dec,
  url    = {https://github.com/shaimaasultan/crt-pairing}
}
```

GitHub's "Cite this repository" button (from [CITATION.cff](CITATION.cff)) gives the same
citation in APA and BibTeX.
