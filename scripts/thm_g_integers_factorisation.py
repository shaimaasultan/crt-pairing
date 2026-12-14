"""Checks for CRT.lean: Theorem 2 for integers (negative values included), and
the uniqueness of prime factorisation (the fundamental theorem of arithmetic).

11 theorems. Run them with
``python verify_all.py --module thm_g_integers_factorisation``.

Lean's integer ``%`` is Euclidean (``emod``): ``-1 % 5 = 4``.
"""

from __future__ import annotations

from collections import Counter
from itertools import combinations_with_replacement

from crt_defs import Prime, prod, v
from lean_semantics import coprime, dvd, emod
from registry import ensure, theorem

INTS = range(-40, 41)
SMALL_PRIMES = [p for p in range(2, 30) if Prime(p)]


def prime_factors(n: int) -> list[int]:
    """The prime factors of ``n > 0`` with multiplicity, by trial division.

    >>> prime_factors(360)
    [2, 2, 2, 3, 3, 5]
    """
    out, p = [], 2
    while n > 1:
        while n % p == 0:
            out.append(p)
            n //= p
        p += 1
    return out


@theorem("int_emod_bounds", "Theorem 2 for integers")
def check_int_emod_bounds() -> int:
    """``int_emod_bounds``: for ``m > 0`` and any integer ``x``,
    ``0 ≤ x % m < m``.

    >>> emod(-7, 5), emod(7, 5)
    (3, 2)
    """
    n_cases = 0
    for m in range(1, 30):
        for x in INTS:
            ensure(0 <= emod(x, m) < m, x, m)
            n_cases += 1
    return n_cases


@theorem("int_emod_eq_iff_dvd", "Theorem 2 for integers")
def check_int_emod_eq_iff_dvd() -> int:
    """``int_emod_eq_iff_dvd``: ``x % m = y % m ↔ m ∣ y - x`` (``m`` natural,
    0 included).

    >>> emod(-1, 5) == emod(9, 5), (9 - (-1)) % 5
    (True, 0)
    """
    n_cases = 0
    for m in range(0, 15):
        for x in range(-20, 21):
            for y in range(-20, 21):
                ensure((emod(x, m) == emod(y, m)) == dvd(m, y - x), m, x, y)
                n_cases += 1
    return n_cases


@theorem("crt_int_unique", "Theorem 2 for integers")
def check_crt_int_unique(bound: int = 11) -> int:
    """``crt_int_unique``: for coprime ``a, b`` and integers ``x, y`` that agree
    mod ``a`` and mod ``b``, ``x ≡ y (mod a b)``.

    >>> emod(-1, 10) == emod(9, 10)
    True
    """
    n_cases = 0
    for a in range(bound):
        for b in range(bound):
            if not coprime(a, b):
                continue
            for x in range(-25, 26):
                for y in range(-25, 26):
                    if emod(x, a) == emod(y, a) and emod(x, b) == emod(y, b):
                        ensure(emod(x, a * b) == emod(y, a * b), a, b, x, y)
                        n_cases += 1
    return n_cases


@theorem("crt_int_exists", "Theorem 2 for integers")
def check_crt_int_exists(bound: int = 10) -> int:
    """``crt_int_exists``: for coprime ``a, b > 0`` and integers ``r, s``, some
    ``x`` with ``0 ≤ x < a b`` has ``x ≡ r (mod a)`` and ``x ≡ s (mod b)``.

    >>> [x for x in range(10) if x % 2 == emod(-1, 2) and x % 5 == emod(-1, 5)]
    [9]
    """
    n_cases = 0
    for a in range(1, bound):
        for b in range(1, bound):
            if not coprime(a, b):
                continue
            for r in range(-12, 13):
                for s in range(-12, 13):
                    ensure(any(emod(x, a) == emod(r, a) and emod(x, b) == emod(s, b)
                               for x in range(a * b)), a, b, r, s)
                    n_cases += 1
    return n_cases


@theorem("crt_int_example", "Theorem 2 for integers")
def check_crt_int_example() -> int:
    """``crt_int_example``: -1 and 9 have the same remainders (1, 4) mod 2 and
    5, and ``-1 % 10 = 9``.

    >>> emod(-1, 2), emod(-1, 5), emod(-1, 10)
    (1, 4, 9)
    """
    ensure(emod(-1, 2) == 1 and emod(-1, 5) == 4)
    ensure(emod(9, 2) == 1 and emod(9, 5) == 4 and emod(-1, 10) == 9)
    return 3


# ---------------------------------------------------------------- factorisation


@theorem("exists_prime_factors", "uniqueness of prime factorisation")
def check_exists_prime_factors(bound: int = 3000) -> int:
    """``exists_prime_factors n``: every ``n > 0`` is a product of primes
    (``1`` is the empty product).

    >>> prime_factors(84), prod(prime_factors(84))
    ([2, 2, 3, 7], 84)
    """
    for n in range(1, bound):
        ps = prime_factors(n)
        ensure(all(Prime(p) for p in ps) and prod(ps) == n, n)
    return bound - 1


def prime_lists(max_len: int = 4):
    for k in range(max_len + 1):
        yield from combinations_with_replacement(SMALL_PRIMES[:6], k)


@theorem("prod_primes_pos", "uniqueness of prime factorisation")
def check_prod_primes_pos() -> int:
    """``prod_primes_pos``: a product of primes is positive.

    >>> prod([2, 3, 3])
    18
    """
    n_cases = 0
    for ps in prime_lists():
        ensure(prod(ps) > 0, ps)
        n_cases += 1
    return n_cases


@theorem("count_eq_v", "uniqueness of prime factorisation")
def check_count_eq_v() -> int:
    """``count_eq_v``: in a list of primes, ``p`` occurs ``v p (prod ps)`` times.

    >>> [2, 2, 2, 3, 3, 5].count(2), v(2, 360)
    (3, 3)
    """
    n_cases = 0
    for ps in prime_lists(5):
        P = prod(ps)
        for p in SMALL_PRIMES:
            ensure(list(ps).count(p) == v(p, P), ps, p)
            n_cases += 1
    return n_cases


@theorem("factorisation_unique", "uniqueness of prime factorisation")
def check_factorisation_unique() -> int:
    """``factorisation_unique``: two lists of primes with the same product are
    permutations of each other.

    Checked on every pair of prime lists (up to 4 primes from 2…13) with the
    same product.

    >>> sorted([5, 3, 2, 3, 2, 2]) == sorted([2, 2, 2, 3, 3, 5])
    True
    """
    by_prod: dict[int, list] = {}
    for ps in prime_lists():
        by_prod.setdefault(prod(ps), []).append(ps)
    n_cases = 0
    for P, lists in by_prod.items():
        for ps in lists:
            for qs in lists:
                ensure(Counter(ps) == Counter(qs), ps, qs)
                n_cases += 1
    return n_cases


@theorem("fundamental_theorem_of_arithmetic", "uniqueness of prime factorisation")
def check_fundamental_theorem_of_arithmetic(bound: int = 1500) -> int:
    """``fundamental_theorem_of_arithmetic n``: every ``n > 0`` is a product of
    primes, and any other list of primes with product ``n`` is a permutation of
    it.

    Checked for ``n < bound``: the factor list exists, and every list of up to
    4 primes from 2…13 whose product is ``n`` has the same multiset.

    >>> prime_factors(360)
    [2, 2, 2, 3, 3, 5]
    """
    by_prod: dict[int, list] = {}
    for ps in prime_lists():
        by_prod.setdefault(prod(ps), []).append(ps)
    n_cases = 0
    for n in range(1, bound):
        ps = prime_factors(n)
        ensure(all(Prime(p) for p in ps) and prod(ps) == n, n)
        for qs in by_prod.get(n, []):
            ensure(Counter(qs) == Counter(ps), n, qs)
        n_cases += 1
    return n_cases


@theorem("factorisation_example", "uniqueness of prime factorisation")
def check_factorisation_example() -> int:
    """``factorisation_example``: 360 = 2·2·2·3·3·5 in any order, with
    ``v 2 = 3``, ``v 3 = 2``, ``v 5 = 1``.

    >>> prod([5, 3, 2, 3, 2, 2]), v(2, 360), v(3, 360), v(5, 360)
    (360, 3, 2, 1)
    """
    ensure(prod([2, 2, 2, 3, 3, 5]) == 360 and prod([5, 3, 2, 3, 2, 2]) == 360)
    ensure(all(Prime(p) for p in [2, 2, 2, 3, 3, 5]))
    ensure([5, 3, 2, 3, 2, 2].count(2) == 3)
    ensure(v(2, 360) == 3 and v(3, 360) == 2 and v(5, 360) == 1)
    return 4
