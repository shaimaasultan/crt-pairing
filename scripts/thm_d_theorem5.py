"""Checks for CRT.lean §13, Theorem 5: ``g(x) = oddLcm(x) · R(x)``, and the
machinery it needs: finite sums and products, primes and Euclid's lemma, the
exponent ``v p m``, odd factorisation, ``oddLcm``, and ``N``, ``e``, ``R``,
``c``, ``Sfac`` with how they change from ``x`` to ``x + 1``.

62 theorems. Run them with ``python verify_all.py --module thm_d_theorem5``.

Theorems quantified over a function ``f : ℕ → ℕ`` are checked on a fixed set
of sample functions (``SAMPLE_FUNCTIONS``): random tables, constants,
identity-like and power-like functions.
"""

from __future__ import annotations

import random
from math import gcd

from crt_defs import (N, OddPrime, Prime, R, Sfac, c, e, g, oddLcm, oddProd,
                      prod, prodTo, sumTo, v)
from lean_semantics import coprime, dvd, ndiv, tsub
from registry import ensure, theorem


def _sample_functions():
    rng = random.Random(5)
    fs = [lambda i: 0, lambda i: 1, lambda i: i, lambda i: i + 1,
          lambda i: 2 ** i, lambda i: i * i % 7, lambda i: 3 if i == 4 else 1]
    for _ in range(20):
        table = [rng.randrange(6) for _ in range(16)]
        fs.append(lambda i, t=table: t[i] if i < len(t) else i % 5)
    return fs


SAMPLE_FUNCTIONS = _sample_functions()
NS = range(13)

# ---------------------------------------------------------------- sums, products


@theorem("sumTo_congr", "Theorem 5: finite sums and products")
def check_sumTo_congr() -> int:
    """``sumTo_congr``: if ``f i = f' i`` for all ``i < n``, the sums up to
    ``n`` are equal.

    Checked by changing each sample function at points ``≥ n``.

    >>> sumTo(lambda i: i, 4), sumTo(lambda i: i if i < 4 else 99, 4)
    (6, 6)
    """
    n_cases = 0
    for f in SAMPLE_FUNCTIONS:
        for n in NS:
            f2 = (lambda i, f=f, n=n: f(i) if i < n else f(i) + 7)
            ensure(sumTo(f, n) == sumTo(f2, n), n)
            n_cases += 1
    return n_cases


@theorem("prodTo_congr", "Theorem 5: finite sums and products")
def check_prodTo_congr() -> int:
    """``prodTo_congr``: if ``f i = f' i`` for all ``i < n``, the products up
    to ``n`` are equal.

    >>> prodTo(lambda i: i + 1, 3), prodTo(lambda i: i + 1 if i < 3 else 0, 3)
    (6, 6)
    """
    n_cases = 0
    for f in SAMPLE_FUNCTIONS:
        for n in NS:
            f2 = (lambda i, f=f, n=n: f(i) if i < n else f(i) + 7)
            ensure(prodTo(f, n) == prodTo(f2, n), n)
            n_cases += 1
    return n_cases


@theorem("sumTo_add", "Theorem 5: finite sums and products")
def check_sumTo_add() -> int:
    """``sumTo_add``: ``Σ (f i + f' i) = Σ f i + Σ f' i``.

    >>> sumTo(lambda i: i + i * i, 4), sumTo(lambda i: i, 4) + sumTo(lambda i: i * i, 4)
    (20, 20)
    """
    n_cases = 0
    for f in SAMPLE_FUNCTIONS[:12]:
        for f2 in SAMPLE_FUNCTIONS[:12]:
            for n in NS:
                ensure(sumTo(lambda i: f(i) + f2(i), n) == sumTo(f, n) + sumTo(f2, n))
                n_cases += 1
    return n_cases


@theorem("prodTo_mul", "Theorem 5: finite sums and products")
def check_prodTo_mul() -> int:
    """``prodTo_mul``: ``∏ (f i · f' i) = ∏ f i · ∏ f' i``.

    >>> prodTo(lambda i: (i + 1) * 2, 3), prodTo(lambda i: i + 1, 3) * 2 ** 3
    (48, 48)
    """
    n_cases = 0
    for f in SAMPLE_FUNCTIONS[:12]:
        for f2 in SAMPLE_FUNCTIONS[:12]:
            for n in NS:
                ensure(prodTo(lambda i: f(i) * f2(i), n)
                       == prodTo(f, n) * prodTo(f2, n))
                n_cases += 1
    return n_cases


@theorem("prodTo_one", "Theorem 5: finite sums and products")
def check_prodTo_one() -> int:
    """``prodTo_one``: if ``f i = 1`` for every ``i < n``, ``∏_{i<n} f i = 1``.

    >>> prodTo(lambda i: 1 if i < 5 else 9, 5)
    1
    """
    n_cases = 0
    for f in SAMPLE_FUNCTIONS:
        for n in NS:
            if all(f(i) == 1 for i in range(n)):
                ensure(prodTo(f, n) == 1, n)
                n_cases += 1
            f1 = (lambda i, f=f, n=n: 1 if i < n else f(i))
            ensure(prodTo(f1, n) == 1)
            n_cases += 1
    return n_cases


@theorem("prodTo_single", "Theorem 5: finite sums and products")
def check_prodTo_single() -> int:
    """``prodTo_single``: if ``q < n`` and ``f i = 1`` for every other ``i < n``,
    the product is ``f q``.

    >>> prodTo(lambda i: 7 if i == 2 else 1, 6)
    7
    """
    n_cases = 0
    for f in SAMPLE_FUNCTIONS:
        for n in NS:
            for q in range(n):
                fq = (lambda i, f=f, q=q: f(i) if i == q else 1)
                ensure(prodTo(fq, n) == fq(q), n, q)
                n_cases += 1
    return n_cases


@theorem("prodTo_extend", "Theorem 5: finite sums and products")
def check_prodTo_extend() -> int:
    """``prodTo_extend``: if ``n ≤ n'`` and ``f k = 1`` for ``n ≤ k < n'``,
    then ``∏_{i<n'} f i = ∏_{i<n} f i``.

    >>> prodTo(lambda i: i + 2 if i < 3 else 1, 8), prodTo(lambda i: i + 2, 3)
    (24, 24)
    """
    n_cases = 0
    for f in SAMPLE_FUNCTIONS:
        for n in NS:
            for n2 in range(n, 15):
                fe = (lambda i, f=f, n=n, n2=n2: 1 if n <= i < n2 else f(i))
                ensure(prodTo(fe, n2) == prodTo(fe, n), n, n2)
                n_cases += 1
    return n_cases


@theorem("dvd_prodTo", "Theorem 5: finite sums and products")
def check_dvd_prodTo() -> int:
    """``dvd_prodTo``: for ``i < n``, ``f i`` divides ``∏_{j<n} f j``.

    >>> prodTo(lambda i: i + 1, 5) % 4
    0
    """
    n_cases = 0
    for f in SAMPLE_FUNCTIONS:
        for n in NS:
            P = prodTo(f, n)
            for i in range(n):
                ensure(dvd(f(i), P), n, i)
                n_cases += 1
    return n_cases


@theorem("sumTo_count", "Theorem 5: finite sums and products")
def check_sumTo_count(bound: int = 40) -> int:
    """``sumTo_count k n``: counting ``i < n`` with ``i + 1 ≤ k`` gives
    ``min(n, k)``.

    >>> sumTo(lambda i: 1 if i + 1 <= 3 else 0, 10)
    3
    """
    for k in range(bound):
        for n in range(bound):
            ensure(sumTo(lambda i: 1 if i + 1 <= k else 0, n) == min(n, k), k, n)
    return bound * bound


# ---------------------------------------------------------------- primes


PRIMES = [p for p in range(200) if Prime(p)]


@theorem("Prime.eq_one_or_self", "Theorem 5: primes and Euclid's lemma")
def check_Prime_eq_one_or_self(bound: int = 200) -> int:
    """``Prime.eq_one_or_self``: the only divisors of a prime ``p`` are 1 and ``p``.

    >>> [d for d in range(1, 14) if 13 % d == 0]
    [1, 13]
    """
    n_cases = 0
    for p in PRIMES:
        for d in range(p + 2):
            if dvd(d, p):
                ensure(d in (1, p), p, d)
                n_cases += 1
    return n_cases


@theorem("exists_prime_dvd", "Theorem 5: primes and Euclid's lemma")
def check_exists_prime_dvd(bound: int = 2000) -> int:
    """``exists_prime_dvd n``: every ``n ≥ 2`` has a prime divisor.

    >>> min(p for p in range(2, 92) if Prime(p) and 91 % p == 0)
    7
    """
    for n in range(2, bound):
        ensure(any(Prime(p) and n % p == 0 for p in range(2, n + 1)), n)
    return bound - 2


@theorem("Prime.coprime_of_not_dvd", "Theorem 5: primes and Euclid's lemma")
def check_Prime_coprime_of_not_dvd(bound: int = 300) -> int:
    """``Prime.coprime_of_not_dvd``: a prime ``p`` not dividing ``a`` is coprime
    to ``a``.

    >>> from math import gcd; gcd(7, 30)
    1
    """
    n_cases = 0
    for p in PRIMES[:20]:
        for a in range(bound):
            if not dvd(p, a):
                ensure(coprime(p, a), p, a)
                n_cases += 1
    return n_cases


@theorem("Prime.dvd_mul", "Theorem 5: primes and Euclid's lemma")
def check_Prime_dvd_mul(bound: int = 60) -> int:
    """``Prime.dvd_mul`` (Euclid's lemma): if a prime divides ``a b`` it divides
    ``a`` or ``b``.

    >>> 6 * 35 % 7, 6 % 7, 35 % 7
    (0, 6, 0)
    """
    n_cases = 0
    for p in PRIMES[:12]:
        for a in range(bound):
            for b in range(bound):
                if dvd(p, a * b):
                    ensure(dvd(p, a) or dvd(p, b), p, a, b)
                    n_cases += 1
    return n_cases


@theorem("Prime.dvd_of_dvd_pow", "Theorem 5: primes and Euclid's lemma")
def check_Prime_dvd_of_dvd_pow(bound: int = 40) -> int:
    """``Prime.dvd_of_dvd_pow``: if a prime divides ``q^E`` it divides ``q``.

    >>> 6 ** 4 % 3, 6 % 3
    (0, 0)
    """
    n_cases = 0
    for p in PRIMES[:10]:
        for q in range(bound):
            for E in range(8):
                if dvd(p, q ** E):
                    ensure(dvd(p, q), p, q, E)
                    n_cases += 1
    return n_cases


@theorem("Prime.eq_of_dvd", "Theorem 5: primes and Euclid's lemma")
def check_Prime_eq_of_dvd() -> int:
    """``Prime.eq_of_dvd``: a prime dividing a prime is that prime.

    >>> [p for p in (2, 3, 5, 7) if 7 % p == 0]
    [7]
    """
    n_cases = 0
    for p in PRIMES:
        for q in PRIMES:
            if dvd(p, q):
                ensure(p == q, p, q)
            n_cases += 1
    return n_cases


# ---------------------------------------------------------------- v p m


@theorem("pow_v_dvd", "Theorem 5: the exponent v p m")
def check_pow_v_dvd(bound: int = 400) -> int:
    """``pow_v_dvd p m``: ``p ^ v p m`` divides ``m``, for all ``p, m``.

    >>> 2 ** v(2, 360), 360 % 2 ** v(2, 360)
    (8, 0)
    """
    n_cases = 0
    for p in range(12):
        for m in range(bound):
            ensure(dvd(p ** v(p, m), m), p, m)
            n_cases += 1
    return n_cases


@theorem("not_pow_succ_v_dvd", "Theorem 5: the exponent v p m")
def check_not_pow_succ_v_dvd(bound: int = 400) -> int:
    """``not_pow_succ_v_dvd``: for ``p > 1``, ``m > 0``, ``p ^ (v p m + 1)`` does
    not divide ``m``.

    >>> 360 % 2 ** (v(2, 360) + 1)
    8
    """
    n_cases = 0
    for p in range(2, 12):
        for m in range(1, bound):
            ensure(not dvd(p ** (v(p, m) + 1), m), p, m)
            n_cases += 1
    return n_cases


@theorem("pow_dvd_iff_le_v", "Theorem 5: the exponent v p m")
def check_pow_dvd_iff_le_v(bound: int = 300) -> int:
    """``pow_dvd_iff_le_v``: for ``p > 1``, ``m > 0``: ``pⁱ ∣ m ↔ i ≤ v p m``.

    >>> [i for i in range(6) if 360 % 2 ** i == 0], v(2, 360)
    ([0, 1, 2, 3], 3)
    """
    n_cases = 0
    for p in range(2, 10):
        for m in range(1, bound):
            vm = v(p, m)
            for i in range(12):
                ensure(dvd(p ** i, m) == (i <= vm), p, m, i)
                n_cases += 1
    return n_cases


@theorem("v_congr", "Theorem 5: the exponent v p m")
def check_v_congr(bound: int = 120) -> int:
    """``v_congr``: for ``p > 1`` and ``a, b > 0``, if ``pⁱ ∣ a ↔ pⁱ ∣ b`` for
    every ``i``, then ``v p a = v p b``.

    Checked for ``p < 8``, ``a, b < bound``; the hypothesis is tested for
    ``i`` up to ``a + b`` (beyond that both sides are false).

    >>> v(3, 18), v(3, 45)
    (2, 2)
    """
    n_cases = 0
    for p in range(2, 8):
        for a in range(1, bound):
            for b in range(1, bound):
                if all(dvd(p ** i, a) == dvd(p ** i, b) for i in range(a + b + 1)):
                    ensure(v(p, a) == v(p, b), p, a, b)
                    n_cases += 1
    return n_cases


@theorem("v_eq_zero", "Theorem 5: the exponent v p m")
def check_v_eq_zero(bound: int = 300) -> int:
    """``v_eq_zero``: if ``p`` does not divide ``m``, ``v p m = 0``.

    >>> v(7, 360)
    0
    """
    n_cases = 0
    for p in range(15):
        for m in range(bound):
            if not dvd(p, m):
                ensure(v(p, m) == 0, p, m)
                n_cases += 1
    return n_cases


@theorem("v_mul_self", "Theorem 5: the exponent v p m")
def check_v_mul_self(bound: int = 300) -> int:
    """``v_mul_self``: for ``p > 1``, ``m > 0``: ``v p (p m) = v p m + 1``.

    >>> v(3, 3 * 18), v(3, 18) + 1
    (3, 3)
    """
    n_cases = 0
    for p in range(2, 12):
        for m in range(1, bound):
            ensure(v(p, p * m) == v(p, m) + 1, p, m)
            n_cases += 1
    return n_cases


@theorem("v_pow_self", "Theorem 5: the exponent v p m")
def check_v_pow_self() -> int:
    """``v_pow_self``: for ``q > 1``: ``v q (q^E) = E``.

    >>> v(5, 5 ** 7)
    7
    """
    n_cases = 0
    for q in range(2, 20):
        for E in range(25):
            ensure(v(q, q ** E) == E, q, E)
            n_cases += 1
    return n_cases


@theorem("v_mul_other", "Theorem 5: the exponent v p m")
def check_v_mul_other(bound: int = 200) -> int:
    """``v_mul_other``: for different primes ``p ≠ q`` and ``m > 0``:
    ``v p (q m) = v p m``.

    >>> v(2, 3 * 40), v(2, 40)
    (3, 3)
    """
    n_cases = 0
    for p in PRIMES[:8]:
        for q in PRIMES[:8]:
            if p == q:
                continue
            for m in range(1, bound):
                ensure(v(p, q * m) == v(p, m), p, q, m)
                n_cases += 1
    return n_cases


@theorem("v_lt", "Theorem 5: the exponent v p m")
def check_v_lt(bound: int = 500) -> int:
    """``v_lt``: for ``p > 1``, ``m > 0``: ``v p m < m``.

    >>> v(2, 1), v(2, 2), v(2, 4)
    (0, 1, 2)
    """
    n_cases = 0
    for p in range(2, 12):
        for m in range(1, bound):
            ensure(v(p, m) < m, p, m)
            n_cases += 1
    return n_cases


# ---------------------------------------------------------------- odd factorisation


@theorem("odd_of_dvd_odd", "Theorem 5: odd factorisation")
def check_odd_of_dvd_odd(bound: int = 300) -> int:
    """``odd_of_dvd_odd``: a divisor of an odd number is odd.

    >>> [d for d in range(1, 46) if 45 % d == 0]
    [1, 3, 5, 9, 15, 45]
    """
    n_cases = 0
    for m in range(1, bound, 2):
        for d in range(m + 1):
            if dvd(d, m):
                ensure(d % 2 == 1, d, m)
                n_cases += 1
    return n_cases


@theorem("factorization", "Theorem 5: odd factorisation")
def check_factorization(bound: int = 120) -> int:
    """``factorization B m``: an odd ``m < B`` is the product over odd primes
    ``p < B`` of ``p ^ v p m``.

    >>> prodTo(lambda p: p ** v(p, 45) if OddPrime(p) else 1, 50)
    45
    """
    n_cases = 0
    for B in range(bound):
        for m in range(1, B, 2):
            ensure(prodTo(lambda p: p ** v(p, m) if OddPrime(p) else 1, B) == m, B, m)
            n_cases += 1
    return n_cases


# ---------------------------------------------------------------- oddLcm


@theorem("oddLcm_pos", "Theorem 5: oddLcm")
def check_oddLcm_pos(bound: int = 150) -> int:
    """``oddLcm_pos x``: ``0 < oddLcm x``.

    >>> oddLcm(0), oddLcm(9)
    (1, 315)
    """
    for x in range(bound):
        ensure(oddLcm(x) > 0, x)
    return bound


@theorem("dvd_oddLcm", "Theorem 5: oddLcm")
def check_dvd_oddLcm(bound: int = 120) -> int:
    """``dvd_oddLcm``: every odd ``k ≤ x`` divides ``oddLcm x``.

    >>> oddLcm(9) % 9, oddLcm(9) % 7
    (0, 0)
    """
    n_cases = 0
    for x in range(bound):
        L = oddLcm(x)
        for k in range(1, x + 1, 2):
            ensure(L % k == 0, k, x)
            n_cases += 1
    return n_cases


@theorem("oddLcm_dvd", "Theorem 5: oddLcm")
def check_oddLcm_dvd(bound: int = 16, ms: int = 2000) -> int:
    """``oddLcm_dvd``: if every odd ``k ≤ x`` divides ``M``, so does
    ``oddLcm x``.

    Checked for ``x < bound`` and every ``M < ms`` meeting the hypothesis,
    plus ``M = 3 · oddLcm x``.

    >>> 945 % oddLcm(9)
    0
    """
    n_cases = 0
    for x in range(bound):
        L = oddLcm(x)
        for M in list(range(ms)) + [3 * L]:
            if all(dvd(k, M) for k in range(1, x + 1, 2)):
                ensure(dvd(L, M), x, M)
                n_cases += 1
    return n_cases


# ---------------------------------------------------------------- steps x → x + 1


@theorem("g_succ", "Theorem 5: steps x → x + 1")
def check_g_succ(bound: int = 200) -> int:
    """``g_succ``: ``g(x+1) = g(x) · (x+1)`` if ``x + 1`` is odd, else ``g(x)``.

    >>> g(9), g(8) * 9
    (945, 945)
    """
    for x in range(bound):
        ensure(g(x + 1) == (g(x) * (x + 1) if (x + 1) % 2 == 1 else g(x)), x)
    return bound


@theorem("div_succ", "Theorem 5: steps x → x + 1")
def check_div_succ(bound: int = 200) -> int:
    """``div_succ``: for ``q > 0``,
    ``(x + 1) / q = x / q + (1 if q ∣ x + 1 else 0)``.

    >>> 9 // 3, 8 // 3 + 1
    (3, 3)
    """
    n_cases = 0
    for q in range(1, 40):
        for x in range(bound):
            ensure((x + 1) // q == x // q + (1 if dvd(q, x + 1) else 0), q, x)
            n_cases += 1
    return n_cases


@theorem("pow_odd", "Theorem 5: steps x → x + 1")
def check_pow_odd() -> int:
    """``pow_odd``: a power of an odd number is odd.

    >>> 3 ** 5 % 2
    1
    """
    n_cases = 0
    for p in range(1, 60, 2):
        for i in range(20):
            ensure(p ** i % 2 == 1, p, i)
            n_cases += 1
    return n_cases


@theorem("quot_parity", "Theorem 5: steps x → x + 1")
def check_quot_parity(bound: int = 300) -> int:
    """``quot_parity``: for odd ``q`` dividing ``y``, ``y / q`` has the parity of ``y``.

    >>> (30 // 5) % 2, 30 % 2
    (0, 0)
    """
    n_cases = 0
    for q in range(1, 40, 2):
        for y in range(bound):
            if dvd(q, y):
                ensure((y // q) % 2 == y % 2, q, y)
                n_cases += 1
    return n_cases


@theorem("N_succ_even", "Theorem 5: steps x → x + 1")
def check_N_succ_even(bound: int = 150) -> int:
    """``N_succ_even``: for odd ``p`` and even ``x + 1``, ``N p i (x+1) = N p i x``.

    >>> N(3, 1, 10), N(3, 1, 9)
    (2, 2)
    """
    n_cases = 0
    for p in range(1, 16, 2):
        for i in range(5):
            for x in range(1, bound, 2):
                ensure(N(p, i, x + 1) == N(p, i, x), p, i, x)
                n_cases += 1
    return n_cases


@theorem("N_succ_odd", "Theorem 5: steps x → x + 1")
def check_N_succ_odd(bound: int = 150) -> int:
    """``N_succ_odd``: for odd ``p`` and odd ``x + 1``,
    ``N p i (x+1) = N p i x + (1 if pⁱ ∣ x + 1 else 0)``.

    >>> N(3, 2, 9), N(3, 2, 8) + 1
    (1, 1)
    """
    n_cases = 0
    for p in range(1, 16, 2):
        for i in range(5):
            for x in range(0, bound, 2):
                ensure(N(p, i, x + 1)
                       == N(p, i, x) + (1 if dvd(p ** i, x + 1) else 0), p, i, x)
                n_cases += 1
    return n_cases


@theorem("N_top", "Theorem 5: steps x → x + 1")
def check_N_top(bound: int = 200) -> int:
    """``N_top``: for ``p > 1``, ``N p (x+1) (x+1) - 1 = 0`` (``p^(x+1) > x+1``).

    >>> N(2, 5, 5)
    0
    """
    n_cases = 0
    for p in range(2, 12):
        for x in range(bound):
            ensure(tsub(N(p, x + 1, x + 1), 1) == 0, p, x)
            n_cases += 1
    return n_cases


ODD_PRIMES = [p for p in PRIMES if p % 2 == 1]


@theorem("e_succ_even", "Theorem 5: steps x → x + 1")
def check_e_succ_even(bound: int = 80) -> int:
    """``e_succ_even``: for an odd prime ``p`` and even ``x + 1``,
    ``e p (x+1) = e p x``.

    >>> e(3, 28), e(3, 27)
    (5, 5)
    """
    n_cases = 0
    for p in ODD_PRIMES[:8]:
        for x in range(1, bound, 2):
            ensure(e(p, x + 1) == e(p, x), p, x)
            n_cases += 1
    return n_cases


@theorem("e_succ_odd", "Theorem 5: steps x → x + 1")
def check_e_succ_odd(bound: int = 80) -> int:
    """``e_succ_odd``: for an odd prime ``p`` and odd ``x + 1``,
    ``e p (x+1) = e p x + c p x``.

    >>> e(3, 27), e(3, 26) + c(3, 26)
    (5, 5)
    """
    n_cases = 0
    for p in ODD_PRIMES[:8]:
        for x in range(0, bound, 2):
            ensure(e(p, x + 1) == e(p, x) + c(p, x), p, x)
            n_cases += 1
    return n_cases


@theorem("e_eq_zero", "Theorem 5: steps x → x + 1")
def check_e_eq_zero() -> int:
    """``e_eq_zero``: for ``p > 1`` and ``x < 3p``, ``e p x = 0``.

    >>> e(5, 14), e(5, 15)
    (0, 1)
    """
    n_cases = 0
    for p in range(2, 25):
        for x in range(3 * p):
            ensure(e(p, x) == 0, p, x)
            n_cases += 1
    return n_cases


@theorem("R_succ", "Theorem 5: steps x → x + 1")
def check_R_succ(bound: int = 70) -> int:
    """``R_succ``: ``R(x+1) = R(x) · Sfac(x)`` if ``x + 1`` is odd, else ``R(x)``.

    >>> R(27), R(26) * Sfac(26)
    (42525, 42525)
    """
    for x in range(bound):
        ensure(R(x + 1) == (R(x) * Sfac(x) if (x + 1) % 2 == 1 else R(x)), x)
    return bound


@theorem("Prime.dvd_prodTo", "Theorem 5: the key step")
def check_Prime_dvd_prodTo() -> int:
    """``Prime.dvd_prodTo``: a prime dividing ``∏_{i<n} f i`` divides some ``f i``.

    >>> [i for i in range(4) if (i + 3) % 5 == 0]
    [2]
    """
    n_cases = 0
    for f in SAMPLE_FUNCTIONS:
        for n in NS:
            P = prodTo(f, n)
            for q in PRIMES[:10]:
                if dvd(q, P):
                    ensure(any(dvd(q, f(i)) for i in range(n)), n, q)
                    n_cases += 1
    return n_cases


@theorem("c_eq", "Theorem 5: the key step")
def check_c_eq(bound: int = 60) -> int:
    """``c_eq``: for an odd prime ``p`` and odd ``x + 1``, if ``k ≤ v p (x+1)``,
    ``k ≤ x`` and ``p^(i+1) ≤ x ↔ i + 1 ≤ k`` for each ``i + 1 ≤ v p (x+1)``,
    then ``c p x = k``.

    Checked for every ``k ≤ x`` meeting the hypotheses.

    >>> c(3, 26), v(3, 27)
    (2, 3)
    """
    n_cases = 0
    for p in ODD_PRIMES[:8]:
        for x in range(0, bound, 2):
            vx = v(p, x + 1)
            for k in range(x + 1):
                if k <= vx and all((p ** (i + 1) <= x) == (i + 1 <= k)
                                   for i in range(vx)):
                    ensure(c(p, x) == k, p, x, k)
                    n_cases += 1
    return n_cases


@theorem("not_pow_dvd_oddLcm", "Theorem 5: the key step")
def check_not_pow_dvd_oddLcm(limit: int = 3000) -> int:
    """``not_pow_dvd_oddLcm``: for an odd prime ``q``, ``E ≥ 1`` and
    ``q^E = x + 1``, ``q^E`` does not divide ``oddLcm x``.

    Checked for every odd prime power ``q^E < limit``.

    >>> oddLcm(26) % 27 != 0
    True
    """
    n_cases = 0
    for q in ODD_PRIMES:
        E = 1
        while q ** E < limit:
            x = q ** E - 1
            ensure(not dvd(q ** E, oddLcm(x)), q, E)
            n_cases += 1
            E += 1
    return n_cases


@theorem("Sfac_eq_gcd", "Theorem 5: the key step")
def check_Sfac_eq_gcd(bound: int = 70) -> int:
    """``Sfac_eq_gcd``: for odd ``x + 1``, ``Sfac x = gcd(oddLcm x, x + 1)``.

    >>> from math import gcd; Sfac(26), gcd(oddLcm(26), 27)
    (9, 9)
    """
    n_cases = 0
    for x in range(0, bound, 2):
        ensure(Sfac(x) == gcd(oddLcm(x), x + 1), x)
        n_cases += 1
    return n_cases


@theorem("g_eq_oddLcm_mul_R", "Theorem 5")
def check_g_eq_oddLcm_mul_R(bound: int = 90) -> int:
    """``g_eq_oddLcm_mul_R`` (**Theorem 5**): ``g(x) = oddLcm(x) · R(x)``,
    where ``R(x) = ∏ P^{e_P(x)}`` over odd primes ``P ≤ x``.

    Checked for all ``x < bound``.

    >>> g(27) == oddLcm(27) * R(27)
    True
    """
    for x in range(bound):
        ensure(g(x) == oddLcm(x) * R(x), x)
    return bound


@theorem("add_g_mod_oddLcm", "Theorem 5")
def check_add_g_mod_oddLcm(bound: int = 90) -> int:
    """``add_g_mod_oddLcm``: ``(N + g N) % oddLcm N = N % oddLcm N``.

    Checked for all ``N < bound``.

    >>> (27 + g(27)) % oddLcm(27) == 27 % oddLcm(27)
    True
    """
    for n in range(bound):
        ensure((n + g(n)) % oddLcm(n) == n % oddLcm(n), n)
    return bound


@theorem("add_g_mod_odd", "Theorem 5")
def check_add_g_mod_odd(bound: int = 70) -> int:
    """``add_g_mod_odd``: ``(N + g N) % m = N % m`` for odd ``m ≤ N``; for
    ``m > N`` it can fail.

    Checked for all ``N < bound`` and odd ``m ≤ N``.

    >>> (8 + g(8)) % 9 == 8 % 9
    False
    >>> (20 + g(20)) % 15 == 20 % 15
    True
    """
    count = 0
    for n in range(bound):
        for m in range(1, n + 1, 2):
            ensure((n + g(n)) % m == n % m, n, m)
            count += 1
    return count


def _coprime_odd_lists(x: int):
    """All lists of up to three pairwise coprime odd moduli ``≤ x``, in
    increasing order (the empty list included)."""
    odds = list(range(1, x + 1, 2))
    yield []
    for i, a in enumerate(odds):
        yield [a]
        for j, b in enumerate(odds[i + 1:], i + 1):
            if coprime(a, b):
                yield [a, b]
                for c in odds[j + 1:]:
                    if coprime(a, c) and coprime(b, c):
                        yield [a, b, c]


@theorem("add_g_mod_odd_le", "Theorem 5")
def check_add_g_mod_odd_le(bound: int = 30) -> int:
    """``add_g_mod_odd_le``: ``(N + g x) % m = N % m`` for odd ``m ≤ x``.

    Checked for ``x < bound``, odd ``m ≤ x`` and ``N < 40``.

    >>> (8 + g(15)) % 9 == 8 % 9
    True
    """
    count = 0
    for x in range(bound):
        for m in range(1, x + 1, 2):
            for n in range(40):
                ensure((n + g(x)) % m == n % m, x, m, n)
                count += 1
    return count


@theorem("add_g_mod_prod", "Theorem 5")
def check_add_g_mod_prod(bound: int = 22) -> int:
    """``add_g_mod_prod``: for pairwise coprime odd ``mᵢ ≤ x``,
    ``(N + g x) % prod ms = N % prod ms``.

    Checked for ``x < bound``, every list of up to three such moduli, and
    ``N < 30``.

    >>> (8 + g(15)) % prod([3, 5, 7]) == 8
    True
    """
    count = 0
    for x in range(bound):
        for ms in _coprime_odd_lists(x):
            M = prod(ms)
            for n in range(30):
                ensure((n + g(x)) % M == n % M, x, ms, n)
                count += 1
    return count


@theorem("prod_dvd_g", "Theorem 5")
def check_prod_dvd_g(bound: int = 26) -> int:
    """``prod_dvd_g``: the product of pairwise coprime odd moduli ``≤ x``
    divides ``g x``.

    Checked for ``x < bound`` and every list of up to three such moduli.

    >>> g(15) % prod([3, 5, 7]) == 0
    True
    >>> g(3) % prod([3, 3]) == 0
    False
    """
    count = 0
    for x in range(bound):
        for ms in _coprime_odd_lists(x):
            ensure(dvd(prod(ms), g(x)), x, ms)
            count += 1
    return count


@theorem("add_g_mod_prod_example", "Theorem 5")
def check_add_g_mod_prod_example() -> int:
    """``add_g_mod_prod_example``: ``3, 5, 7`` with ``x = 15``, ``N = 8``."""
    ensure(2 * 2 * 35 + 3 * 1 * 21 + 1 * 1 * 15 == 2 * 105 + 8)
    ensure(g(15) == 105 * 19305 and (8 + g(15)) % 105 == 8)
    return 1


@theorem("oddProd_pos", "Theorem 5")
def check_oddProd_pos(bound: int = 60) -> int:
    """``oddProd_pos``: ``0 < oddProd k``. Checked for ``k < bound``.

    >>> oddProd(3)
    105
    """
    for k in range(bound):
        ensure(oddProd(k) > 0, k)
    return bound


@theorem("g_pos", "Theorem 5")
def check_g_pos(bound: int = 120) -> int:
    """``g_pos``: ``0 < g x``. Checked for ``x < bound``."""
    for x in range(bound):
        ensure(g(x) > 0, x)
    return bound


@theorem("add_lt_mul_of_coprime", "Theorem 5")
def check_add_lt_mul_of_coprime(bound: int = 120) -> int:
    """``add_lt_mul_of_coprime``: coprime ``a, b ≥ 2`` have ``a + b < ab``.

    >>> 2 + 3 < 2 * 3
    True
    """
    count = 0
    for a in range(2, bound):
        for b in range(2, bound):
            if coprime(a, b):
                ensure(a + b < a * b, a, b)
                count += 1
    return count


@theorem("eq_add_iff_swapped", "Theorem 5")
def check_eq_add_iff_swapped(bound: int = 30) -> int:
    """``eq_add_iff_swapped``: for coprime ``a, b ≥ 2``, ``N = a + b`` iff
    ``N % a = b % a``, ``N % b = a % b`` and ``N < ab``.

    Checked for ``a, b < bound`` and every ``N < ab + 5``.

    >>> (12 % 5, 7 % 5, 12 % 7, 12 < 35)
    (2, 2, 5, True)
    """
    count = 0
    for a in range(2, bound):
        for b in range(2, bound):
            if not coprime(a, b):
                continue
            for n in range(a * b + 5):
                lhs = n == a + b
                rhs = n % a == b % a and n % b == a % b and n < a * b
                ensure(lhs == rhs, a, b, n)
                count += 1
    return count


@theorem("eq_add_iff_g", "Theorem 5")
def check_eq_add_iff_g(bound: int = 22) -> int:
    """``eq_add_iff_g``: for coprime odd ``a, b ≤ x``, ``N = a + b`` iff
    ``g x // a + g x // b = N · (g x // (ab))``.

    Checked for ``x < bound``, all such ``a, b`` and ``N < 2x + 3``.

    >>> g(12) // 5 + g(12) // 7 == 12 * (g(12) // 35)
    True
    """
    count = 0
    for x in range(bound):
        G = g(x)
        for a in range(1, x + 1, 2):
            for b in range(1, x + 1, 2):
                if not coprime(a, b):
                    continue
                for n in range(2 * x + 3):
                    ensure((n == a + b) == (G // a + G // b == n * (G // (a * b))),
                           x, a, b, n)
                    count += 1
    return count


@theorem("eq_add_examples", "Theorem 5")
def check_eq_add_examples() -> int:
    """``eq_add_examples``: ``12 = 5 + 7`` in both forms; ``9 ∤ g 6``."""
    ensure(12 % 5 == 7 % 5 and 12 % 7 == 5 % 7 and 12 < 35)
    ensure(g(12) == 10395 and g(12) // 5 + g(12) // 7 == 12 * (g(12) // 35) == 3564)
    ensure(g(6) == 15 and g(6) % 9 != 0)
    return 1


@theorem("add3_lt_mul3", "Theorem 5")
def check_add3_lt_mul3(bound: int = 30) -> int:
    """``add3_lt_mul3``: for coprime ``a, b ≥ 2`` and ``c ≥ 2``,
    ``a + b + c < abc``.

    >>> 2 + 3 + 2 < 2 * 3 * 2
    True
    """
    count = 0
    for a in range(2, bound):
        for b in range(2, bound):
            if not coprime(a, b):
                continue
            for c in range(2, bound):
                ensure(a + b + c < a * b * c, a, b, c)
                count += 1
    return count


@theorem("eq_add3_iff_swapped", "Theorem 5")
def check_eq_add3_iff_swapped(bound: int = 12) -> int:
    """``eq_add3_iff_swapped``: for pairwise coprime ``a, b, c ≥ 2``,
    ``N = a + b + c`` iff ``N ≡ b + c (mod a)``, ``N ≡ a + c (mod b)``,
    ``N ≡ a + b (mod c)`` and ``N < abc``.

    Checked for ``a, b, c < bound`` and every ``N < abc + 3``.

    >>> (15 % 3, 12 % 3, 15 % 5, 10 % 5, 15 % 7, 8 % 7)
    (0, 0, 0, 0, 1, 1)
    """
    count = 0
    for a in range(2, bound):
        for b in range(2, bound):
            for c in range(2, bound):
                if not (coprime(a, b) and coprime(a, c) and coprime(b, c)):
                    continue
                for n in range(a * b * c + 3):
                    lhs = n == a + b + c
                    rhs = (n % a == (b + c) % a and n % b == (a + c) % b
                           and n % c == (a + b) % c and n < a * b * c)
                    ensure(lhs == rhs, a, b, c, n)
                    count += 1
    return count


@theorem("consecutive_triple", "Theorem 5")
def check_consecutive_triple(bound: int = 2000) -> int:
    """``consecutive_triple``: for ``a, b, c = n+1, n+2, n+3``,
    ``ab + bc + ca = (a + b + c − 1) + 3ab``.

    >>> 5 * 6 + 6 * 7 + 5 * 7, (5 + 6 + 7 - 1) + 3 * 5 * 6
    (107, 107)
    """
    for n in range(bound):
        a, b, c = n + 1, n + 2, n + 3
        ensure(a * b + b * c + a * c == (a + b + c - 1) + 3 * a * b, n)
    return bound


@theorem("eq_add3_examples", "Theorem 5")
def check_eq_add3_examples() -> int:
    """``eq_add3_examples``: ``15 = 3 + 5 + 7``; the triples 2–4, 5–7, 8–10."""
    ensure(15 % 3 == 12 % 3 and 15 % 5 == 10 % 5 and 15 % 7 == 8 % 7 and 15 < 105)
    ensure(2 * 3 + 3 * 4 + 2 * 4 == 26 and 26 - 8 == 3 * (2 * 3))
    ensure(5 * 6 + 6 * 7 + 5 * 7 == 107 and 107 - 17 == 3 * (5 * 6))
    ensure(8 * 9 + 9 * 10 + 8 * 10 == 242 and 242 - 26 == 3 * (8 * 9))
    return 1


@theorem("ratio_examples", "Theorem 5")
def check_ratio_examples() -> int:
    """``ratio_examples``: ``R`` at 8, 9, 15, 21, 27 and the exponents at 27.

    >>> [R(x) for x in (8, 9, 15, 21, 27)]
    [1, 3, 45, 945, 42525]
    """
    ensure(R(8) == 1 and R(9) == 3 and R(15) == 45 and R(21) == 945)
    ensure(R(27) == 42525)
    ensure(e(3, 27) == 5 and e(5, 27) == 2 and e(7, 27) == 1 and e(11, 27) == 0)
    ensure(oddLcm(9) == 315 and g(27) == oddLcm(27) * 42525)
    return 4
