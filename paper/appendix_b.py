"""Build Appendix B of the paper: the full listing of CRT.lean, with its introduction.

Usage: python appendix_b.py ../CRT.lean appendix_b.html
"""
import html, sys

src, out = sys.argv[1], sys.argv[2]
code = html.escape(open(src, encoding='utf-8').read().rstrip('\n'))
page = f"""<!DOCTYPE html><html><head><meta charset="utf-8"><style>
@page {{ size: 210mm 297mm; margin: 20mm 20mm 24mm 20mm; }}
html {{ -webkit-print-color-adjust: exact; print-color-adjust: exact; }}
body {{ margin:0; font-family: "Liberation Serif", "Times New Roman", serif; font-size: 11pt;
       line-height: 1.5; color: #1a1a1a; text-align: justify; }}
h2 {{ font-size: 13pt; font-weight: bold; margin: 0 0 6pt 0; line-height:1.3; }}
p {{ margin: 0 0 9pt 0; }}
code {{ font-family: "Liberation Mono", Consolas, "Courier New", monospace; font-size: 9.5pt; }}
pre {{ font-family: "Liberation Mono", Consolas, "Courier New", monospace; font-size: 9pt;
      line-height: 12.7pt; background: #f6f6f4; border: 0.75pt solid #ccc; padding: 10pt 14pt;
      margin: 12pt 0 0 0; white-space: pre; text-align: left;
      -webkit-box-decoration-break: clone; box-decoration-break: clone; }}
</style></head><body>
<h2>Appendix B. Lean formalisation</h2>
<p>The verification program above checks the numerical claims of this paper on finitely many cases.
The following Lean 4 file, <code>CRT.lean</code>, goes further and machine-checks the theorems
themselves. It uses only the core Lean library, with no Mathlib, so Bézout's identity is proved
at the start and then used to construct the idempotents of Section 5.</p>
<p>The file proves Theorem 1 and both unpairing formulas; Theorem 2 for all coprime <i>a</i> and
<i>b</i>, as injectivity together with surjectivity, so that every remainder pair is hit by exactly
one residue modulo <i>ab</i>. Existence is proved twice: once by the idempotent construction,
and once by the counting argument of the text, from uniqueness and the pigeonhole principle
(a one-to-one map of {{0, …, <i>n</i> − 1}} into itself is onto), with no use of Bézout's
identity. For arbitrary moduli the file proves the general form of Theorem 2: a remainder
pair (<i>r</i>, <i>s</i>) is reached exactly when <i>r</i> ≡ <i>s</i> (mod gcd(<i>a</i>, <i>b</i>)),
and the solution is then unique modulo lcm(<i>a</i>, <i>b</i>), as with moduli 4 and 6, where
(1, 3) is reached by 9 but (1, 2) is not. The same holds for any number of moduli: a system of
congruences <i>x</i> ≡ <i>r<sub>i</sub></i> (mod <i>m<sub>i</sub></i>) is solvable exactly when every two of
them agree modulo gcd(<i>m<sub>i</sub></i>, <i>m<sub>j</sub></i>), and the solution is then unique
modulo the lcm of all the moduli. With moduli 4, 6 and 10, for instance, <i>x</i> ≡ 1, 3, 5 is
solved by 45, unique modulo 60. The step from two moduli to <i>n</i> rests on a divisibility
fact proved one prime power at a time. Uniqueness and existence are also proved for any
integers, negative ones included, with remainders taken in 0, …, <i>m</i> − 1, for any nonzero
integer moduli (a congruence modulo −<i>m</i> is one modulo <i>m</i>), and for any number of
pairwise coprime moduli. The <i>n</i>-moduli theorems are also stated for families of moduli
<i>m</i>(<i>i</i>) indexed by <i>i</i> &lt; <i>k</i>, in the coprime case and in the general one. It also proves digitwise recovery of every number from <i>f</i><sub>2</sub> and
<i>f</i><sub>5</sub>; the criterion that two positive moduli separate the ten digits exactly when
lcm(<i>a</i>, <i>b</i>) ≥ 10; the uniqueness of 2 and 3 as the consecutive sum-and-product pair;
and Theorems 3 and 4, the latter for any list of pairwise coprime moduli by induction from
Theorem 2. It also defines a function <code>crt a b r s</code> that computes the solution
<i>k</i>, following the reconstruction of Section 5: the extended Euclidean algorithm gives
<i>u</i> and <i>v</i> with <i>ua</i> + <i>vb</i> = 1, the idempotents are <i>vb</i> and <i>ua</i>,
and <i>k</i> = (<i>vb</i>&thinsp;<i>r</i> + <i>ua</i>&thinsp;<i>s</i>) mod <i>ab</i>. The file proves
that <i>k</i> has the required remainders, is below <i>ab</i> and is the only such residue, and
gives the same for <i>n</i> moduli with <code>crtList</code>; the worked examples of
Sections 3, 4, 9 and 10 and both rows of Table 1 are recomputed with it. Finally, the file
proves that the pairing is a ring isomorphism ℤ/<i>ab</i> ≅ ℤ/<i>a</i> × ℤ/<i>b</i>: the pairing
map sends sums, products and 1 modulo <i>ab</i> to componentwise sums, products and (1, 1), and
<code>crt</code> is its two-sided inverse, so remainders can be added and multiplied separately
before reconstruction. This is also packaged as a single object: <code>crtIso</code> is a
ring isomorphism between core Lean's <code>Fin (a * b)</code> and
<code>Fin a × Fin b</code>, bundling both maps, the two inverse laws, and the preservation of
sums, products and 1. The same holds for <i>n</i> moduli: for pairwise coprime
<i>m</i><sub>1</sub>, …, <i>m<sub>n</sub></i> with product <i>M</i>, the map sending <i>x</i> to its
list of remainders respects sums, products and 1, and <code>crtList</code> is its two-sided
inverse, so ℤ/<i>M</i> ≅ ℤ/<i>m</i><sub>1</sub> × ⋯ × ℤ/<i>m<sub>n</sub></i>. This too is
packaged as a single object, <code>crtPiIso</code>, from <code>Fin M</code> to the family of
<code>Fin m<sub>i</sub></code>, with sums and products taken index by index. The file then
turns to units: a residue has an inverse modulo <i>n</i> exactly when it is coprime to <i>n</i>,
and under the isomorphism the units of ℤ/<i>ab</i> correspond exactly to pairs of units of
ℤ/<i>a</i> and ℤ/<i>b</i>. This is also packaged as a single group isomorphism,
<code>crtUnitsIso</code>, between the units of ℤ/<i>ab</i> and pairs of units of ℤ/<i>a</i> and
ℤ/<i>b</i>, obtained by restricting <code>crtIso</code>; every unit is shown to have an inverse.
Counting them proves that Euler's totient is multiplicative,
φ(<i>ab</i>) = φ(<i>a</i>)φ(<i>b</i>) for coprime <i>a</i> and <i>b</i>. The count follows the counting
proof of Theorem 2: the residues below <i>ab</i> are matched one to one with the cells of the
<i>a</i> × <i>b</i> grid, and the units fill a φ(<i>a</i>) × φ(<i>b</i>) block of cells. For Section 13, the file studies the odd product
<i>g</i>(<i>x</i>) = 1 · 3 · 5 ⋯, the product of the odd numbers up to <i>x</i>, obtained by
stripping the even factors from <i>x</i>!. It proves
<i>x</i>! = 2<sup>⌊<i>x</i>/2⌋</sup> ⌊<i>x</i>/2⌋! <i>g</i>(<i>x</i>) for every <i>x</i>, so that
<i>g</i>(2<i>k</i>&nbsp;+&nbsp;1) = (2<i>k</i>&nbsp;+&nbsp;1)!/(2<sup><i>k</i></sup><i>k</i>!) and
<i>g</i>(2<i>k</i>) = (2<i>k</i>)!/(2<sup><i>k</i></sup><i>k</i>!); that <i>g</i>(<i>x</i>) is a
multiple of every odd <i>m</i> ≤ <i>x</i>, hence 0 in ℤ/<i>m</i>; that in ℤ/<i>n</i>, when
2<sup>⌊<i>x</i>/2⌋</sup> ⌊<i>x</i>/2⌋! is invertible modulo <i>n</i>, <i>g</i>(<i>x</i>) is
<i>x</i>! times that inverse, computed by the same extended Euclidean algorithm; and that
<i>g</i>(<i>x</i>) modulo <i>ab</i> is rebuilt by <code>crt</code> from its remainders modulo
<i>a</i> and <i>b</i>. It then proves Theorem 5, the exact formula for how far <i>g</i>(<i>x</i>) exceeds
the least common multiple <i>L</i>(<i>x</i>) of the odd numbers up to <i>x</i>:
<i>g</i>(<i>x</i>) = <i>L</i>(<i>x</i>) · ∏<sub><i>P</i></sub> <i>P</i><sup><i>e<sub>P</sub></i>(<i>x</i>)</sup>,
the product taken over odd primes <i>P</i>, with
<i>e<sub>P</sub></i>(<i>x</i>) = Σ<sub><i>i</i>≥1</sub> max(<i>N<sub>i</sub></i> − 1, 0) and
<i>N<sub>i</sub></i> = ⌊(⌊<i>x</i>/<i>P<sup>i</sup></i>⌋ + 1)/2⌋ the number of odd multiples of
<i>P<sup>i</sup></i> up to <i>x</i>. The first odd multiple of each <i>P<sup>i</sup></i> enters the
lcm, and each later one, at steps of 2<i>P<sup>i</sup></i>, adds one factor <i>P</i>; and Theorem 6, the jump rule, is proved
in full: the ratio is unchanged at even numbers and at primes, is multiplied by
<i>P</i><sup><i>E</i>−1</sup> at an odd prime power <i>P<sup>E</sup></i>, and by <i>m</i> itself at an
odd <i>m</i> &gt; 1 that is not a prime power; consequently it changes from <i>m</i> − 1 to <i>m</i>
if and only if <i>m</i> is an odd composite number, that is, a number crossed out by the sieve of
Eratosthenes. It also proves Theorems 7, 8, 9 and 10 of Appendix D: an odd prime <i>P</i> divides the
ratio <i>R</i>(<i>x</i>) exactly when <i>x</i> ≥ 3<i>P</i>, so a new prime does not enter the ratio at
<i>P</i>, where it only joins the lcm, but at the composite 3<i>P</i>, and every prime that newly
divides the ratio enters this way (<code>prime_enters_ratio</code>); counting them, <i>R</i>(<i>x</i>)
has exactly π<sub>odd</sub>(⌊<i>x</i>/3⌋) distinct prime factors, where π<sub>odd</sub>(<i>n</i>) is
the number of odd primes up to <i>n</i> (<code>primeCountR_eq</code>). For Theorem 9 it proves
that the gap between the two counts is the number of odd primes in (⌊<i>x</i>/3⌋, <i>x</i>], the primes still
waiting (<code>oddPrimeCount_eq_primeCountR_add_waiting</code>), and that the next prime to enter is the
smallest odd prime <i>Q</i> above ⌊<i>x</i>/3⌋, which enters at 3<i>Q</i> and not before
(<code>next_prime_enters</code>); that some prime is always waiting is checked for 3 ≤ <i>x</i> &lt; 10,000
(<code>waiting_prime_check</code>), since its proof for every <i>x</i> needs Bertrand's postulate.
It proves Theorem 10, the higher staircases: for an odd prime <i>P</i> and 2<i>j</i> + 1 ≤ 3<i>P</i>,
<i>P<sup>j</sup></i> divides <i>R</i>(<i>x</i>) exactly when <i>x</i> ≥ (2<i>j</i> + 1)<i>P</i> (<code>pow_dvd_R_iff</code>), so
<i>P</i><sup>2</sup> enters at 5<i>P</i> and <i>P</i><sup>3</sup> at 7<i>P</i>, and the primes with <i>p<sup>j</sup></i> | <i>R</i>(<i>x</i>)
number π<sub>odd</sub>(⌊<i>x</i>/(2<i>j</i> + 1)⌋) for 1 ≤ <i>j</i> ≤ 4 (<code>primeCountRPow_eq</code>), and Corollary D1:
between (2<i>j</i> + 1)<i>P</i> and (2<i>j</i> + 3)<i>P</i> the exponent of <i>P</i> stays <i>j</i>, so each power lasts
<i>P</i> odd numbers (<code>e_eq_of_plateau</code>, <code>e_plateau_odd</code>).
As corollaries of Theorem 5, adding the odd product changes no odd remainder:
<i>N</i> + <i>g</i>(<i>N</i>) ≡ <i>N</i> modulo <i>L</i>(<i>N</i>), and so modulo every odd <i>m</i> ≤ <i>N</i>
(<code>add_g_mod_oddLcm</code>, <code>add_g_mod_odd</code>); and for pairwise coprime odd moduli
<i>m</i><sub>1</sub>, …, <i>m<sub>k</sub></i> ≤ <i>x</i>, <i>N</i> + <i>g</i>(<i>x</i>) ≡ <i>N</i> modulo their
product, which therefore divides <i>g</i>(<i>x</i>) (<code>add_g_mod_prod</code>, <code>prod_dvd_g</code>).
Divided by the product <i>M</i>, this is the reciprocal form of the CRT,
<i>N</i>/<i>M</i> = Σ <i>r<sub>i</sub></i><i>u<sub>i</sub></i>/<i>m<sub>i</sub></i> − <i>k</i> with <i>k</i> a whole number
and <i>u<sub>i</sub></i> the inverse of <i>M</i>/<i>m<sub>i</sub></i> modulo <i>m<sub>i</sub></i>, and adding
<i>g</i>(<i>x</i>) only adds the whole number <i>g</i>(<i>x</i>)/<i>M</i>; with 3, 5, 7 and <i>N</i> = 8,
2·2/3 + 3·1/5 + 1·1/7 = 2 + 8/105 (<code>add_g_mod_prod_example</code>).
It proves two exact restatements of <i>N</i> = <i>a</i> + <i>b</i>, used in Appendix E: for coprime
<i>a</i>, <i>b</i> ≥ 2, <i>N</i> = <i>a</i> + <i>b</i> exactly when <i>N</i> ≡ <i>b</i> (mod <i>a</i>),
<i>N</i> ≡ <i>a</i> (mod <i>b</i>) and <i>N</i> &lt; <i>ab</i> (<code>eq_add_iff_swapped</code>); and for coprime
odd <i>a</i>, <i>b</i> ≤ <i>x</i>, exactly when <i>g</i>(<i>x</i>)/<i>a</i> + <i>g</i>(<i>x</i>)/<i>b</i> =
<i>N</i> · <i>g</i>(<i>x</i>)/(<i>ab</i>) (<code>eq_add_iff_g</code>).
For three pairwise coprime <i>a</i>, <i>b</i>, <i>c</i> ≥ 2 it proves that <i>N</i> = <i>a</i> + <i>b</i> + <i>c</i>
exactly when <i>N</i> ≡ <i>b</i> + <i>c</i> (mod <i>a</i>), <i>N</i> ≡ <i>a</i> + <i>c</i> (mod <i>b</i>),
<i>N</i> ≡ <i>a</i> + <i>b</i> (mod <i>c</i>) and <i>N</i> &lt; <i>abc</i> (<code>eq_add3_iff_swapped</code>), and
that consecutive triples satisfy 1/<i>a</i> + 1/<i>b</i> + 1/<i>c</i> − (<i>a</i> + <i>b</i> + <i>c</i> − 1)/(<i>abc</i>) =
3/<i>c</i>, in whole-number form (<code>consecutive_triple</code>).
Since core Lean has no prime factorisation, the file proves what this needs from scratch: primes,
Euclid's lemma, the exponent of a prime in a number, and that every odd number is the product of
its prime powers. With these it also proves the fundamental theorem of arithmetic: every
positive integer is a product of primes, and any two such products consist of the same primes,
each the same number of times, so the factorisation is unique up to order. Every numerical check
of the verification program is also restated and checked.
One statement is phrased slightly differently from the text: a number is given to
<i>f<sub>m</sub></i> as its list of decimal digits.</p>
<p>The file was checked with Lean 4.36.0 by running <code>lean CRT.lean</code>, which reports no
errors or warnings. It contains no <code>sorry</code>, and its theorems depend only on Lean's
standard axioms (<code>propext</code>, <code>Quot.sound</code> and <code>Classical.choice</code>).</p>
<pre>{code}</pre>
</body></html>"""
open(out, 'w', encoding='utf-8').write(page)
