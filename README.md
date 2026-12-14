# The Chinese Remainder Theorem: The Pairing Behind the Combinations

A paper by Shaimaa Soltan, with a complete Lean 4 formalisation.

## Files

| File | Contents |
|---|---|
| `chinese-remainder-theorem-pairing 2.pdf` | The original paper (10 pages). |
| `chinese-remainder-theorem-pairing 3.pdf` | The current version (65 pages): adds Section 13 (the odd product and the jump rule) and Appendix B (the full Lean file). |
| `CRT.lean` | Lean 4 formalisation of every theorem in the paper. |
| `lean-toolchain` | The Lean version the proofs are checked with (4.36.0). |
| `COMPARISON.md` | How `CRT.lean` compares with Mathlib: coverage, pros and cons, and what is still missing. |

## Checking the proofs

`CRT.lean` uses only the core Lean library (no Mathlib). The `lean-toolchain` file pins Lean 4.36.0, so with [elan](https://github.com/leanprover/elan) installed, running this in the repository folder downloads that version if needed and checks the file:

```
lean CRT.lean
```

It reports no errors or warnings, contains no `sorry`, and its theorems use only Lean's standard axioms (`propext`, `Quot.sound`, `Classical.choice`).

## What is proved

- **Theorem 1** (pairing of digits) and both unpairing formulas, `(5r₂ + 6r₅) mod 10` and `(4r₃ + 9r₄) mod 12`.
- **Theorem 2** (CRT) for all coprime `a, b`: existence, uniqueness, and a function `crt a b r s` that computes the solution via the extended Euclidean algorithm. Existence is also proved by the paper's counting argument (`crt_exists_by_counting`, via the pigeonhole principle `inj_surj`).
- **Theorem 2 for integers** (`crt_int_unique`, `crt_int_exists`): the same results for any integers, negative ones included.
- **CRT for any moduli** (`crt_general`): `(r, s)` is reached exactly when `r ≡ s (mod gcd a b)`, and the solution is then unique modulo `lcm a b`. For any number of moduli (`crt_general_list`), a system is solvable exactly when every two congruences agree modulo the gcd of their moduli, and the solution is unique modulo the lcm of all of them.
- **The ring isomorphism** ℤ/ab ≅ ℤ/a × ℤ/b: the pairing map respects `+`, `×` and `1`, and `crt` is its inverse; packaged as one object, `crtIso : FinRingIso (a * b) a b`, between `Fin (a * b)` and `Fin a × Fin b`.
- **Units and Euler's totient**: `x` is invertible mod `n` iff it is coprime to `n` (`unit_iff_coprime`); `crtIso` matches units of ℤ/ab with pairs of units (`crtIso_units`); and φ(ab) = φ(a)·φ(b) for coprime `a, b` (`totient_mul`), by the same counting as Theorem 2.
- **Theorems 3 and 4**: CRT for three and for any number of pairwise coprime moduli (`crtList`), and Theorem 4 as a ring isomorphism ℤ/M ≅ ℤ/m₁ × ⋯ × ℤ/mₙ (`crtList_ring_iso`), packaged as one object, `crtPiIso : FinPiRingIso M ms`, from `Fin M` to the family of `Fin mᵢ`.
- Failure for non-coprime moduli, digitwise recovery, the `lcm ≥ 10` criterion, and the uniqueness of 2 and 3 as the consecutive sum-and-product pair.
- **Section 13**: the odd product `g(x) = 1 · 3 · 5 ⋯`, with `x! = 2^⌊x/2⌋ · ⌊x/2⌋! · g(x)`;
  **Theorem 5**, `g(x) = lcm(odd numbers ≤ x) · ∏ P^e_P(x)`;
  **Theorem 6**, the jump rule: the ratio changes exactly at the odd composite numbers.
- Primes, Euclid's lemma and prime factorisation, built from scratch for the above, and the **fundamental theorem of arithmetic**: every `n > 0` is a product of primes, unique up to order (`fundamental_theorem_of_arithmetic`, `factorisation_unique`).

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
