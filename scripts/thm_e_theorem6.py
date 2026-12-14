"""Checks for CRT.lean §13, Theorem 6: the jump rule, i.e. how
``R(x) = g(x) / oddLcm(x)`` changes from ``x`` to ``x + 1``.

* ``x + 1`` even, or an odd prime: ``R`` does not change.
* ``x + 1 = qᴱ``, an odd prime power with ``E ≥ 2``: ``R`` gains ``q^(E-1)``.
* ``x + 1`` odd and not a prime power: ``R`` gains ``x + 1``.
So ``R`` jumps exactly at the odd composites (``R_jump_iff``).

10 theorems. Run them with ``python verify_all.py --module thm_e_theorem6``.
"""

from __future__ import annotations

from functools import lru_cache
from math import gcd

from crt_defs import OddPrime, Prime, R, oddLcm, prodTo
from lean_semantics import is_prime_power
from registry import ensure, theorem

BOUND = 250


@lru_cache(maxsize=None)
def Rc(x: int) -> int:
    """``R(x)``, cached (it is used many times below)."""
    return R(x)


def odd_prime_powers(limit: int):
    """All ``(q, E, qᴱ)`` with ``q`` an odd prime, ``E ≥ 1`` and ``qᴱ < limit``."""
    for q in range(3, limit, 2):
        if OddPrime(q):
            E = 1
            while q ** E < limit:
                yield q, E, q ** E
                E += 1


@theorem("gcd_oddLcm_prime_pow", "Theorem 6: the jump rule")
def check_gcd_oddLcm_prime_pow(limit: int = 2200) -> int:
    """``gcd_oddLcm_prime_pow``: if ``x + 1 = qᴱ`` (odd prime ``q``, ``E ≥ 1``),
    then ``gcd(oddLcm x, x + 1) = q^(E-1)``.

    Checked for every odd prime power below ``limit``.

    >>> gcd(oddLcm(26), 27)
    9
    """
    n_cases = 0
    for q, E, m in odd_prime_powers(limit):
        ensure(gcd(oddLcm(m - 1), m) == q ** (E - 1), q, E)
        n_cases += 1
    return n_cases


@theorem("dvd_oddLcm_of_not_prime_pow", "Theorem 6: the jump rule")
def check_dvd_oddLcm_of_not_prime_pow(limit: int = 2200) -> int:
    """``dvd_oddLcm_of_not_prime_pow``: if ``x + 1`` is odd, ``x > 0``, and
    ``x + 1`` is no prime power, then ``x + 1`` divides ``oddLcm x``.

    Checked for all odd ``x + 1 < limit``.

    >>> oddLcm(14) % 15
    0
    """
    n_cases = 0
    for m in range(3, limit, 2):
        if not is_prime_power(m):
            ensure(oddLcm(m - 1) % m == 0, m)
            n_cases += 1
    return n_cases


@theorem("R_jump_even", "Theorem 6: the jump rule")
def check_R_jump_even(bound: int = BOUND) -> int:
    """``R_jump_even``: for even ``x + 1``, ``R(x+1) = R(x)``.

    >>> R(10), R(9)
    (3, 3)
    """
    n_cases = 0
    for x in range(1, bound, 2):
        ensure(Rc(x + 1) == Rc(x), x)
        n_cases += 1
    return n_cases


@theorem("R_jump_prime_pow", "Theorem 6: the jump rule")
def check_R_jump_prime_pow(bound: int = BOUND) -> int:
    """``R_jump_prime_pow``: if ``x + 1 = qᴱ`` (odd prime ``q``, ``E ≥ 1``),
    ``R(x+1) = R(x) · q^(E-1)``.

    >>> R(27), R(26) * 3 ** 2
    (42525, 42525)
    """
    n_cases = 0
    for q, E, m in odd_prime_powers(bound):
        ensure(Rc(m) == Rc(m - 1) * q ** (E - 1), q, E)
        n_cases += 1
    return n_cases


@theorem("R_jump_prime", "Theorem 6: the jump rule")
def check_R_jump_prime(bound: int = BOUND) -> int:
    """``R_jump_prime``: if ``x + 1`` is an odd prime, ``R(x+1) = R(x)``.

    >>> R(23), R(22)
    (945, 945)
    """
    n_cases = 0
    for x in range(bound):
        if OddPrime(x + 1):
            ensure(Rc(x + 1) == Rc(x), x)
            n_cases += 1
    return n_cases


@theorem("R_jump_not_prime_pow", "Theorem 6: the jump rule")
def check_R_jump_not_prime_pow(bound: int = BOUND) -> int:
    """``R_jump_not_prime_pow``: if ``x + 1`` is odd, ``x > 0`` and ``x + 1`` is
    no prime power, ``R(x+1) = R(x) · (x+1)``.

    >>> R(15), R(14) * 15
    (45, 45)
    """
    n_cases = 0
    for x in range(1, bound):
        if (x + 1) % 2 == 1 and not is_prime_power(x + 1):
            ensure(Rc(x + 1) == Rc(x) * (x + 1), x)
            n_cases += 1
    return n_cases


@theorem("prodTo_pos", "Theorem 6: the jump rule")
def check_prodTo_pos() -> int:
    """``prodTo_pos``: a product of positive factors is positive.

    >>> prodTo(lambda i: i + 1, 6)
    720
    """
    n_cases = 0
    for k in range(1, 6):
        for n in range(15):
            ensure(prodTo(lambda i: (i % k) + 1, n) > 0, k, n)
            n_cases += 1
    return n_cases


@theorem("R_pos", "Theorem 6: the jump rule")
def check_R_pos(bound: int = BOUND) -> int:
    """``R_pos x``: ``0 < R(x)``.

    >>> R(0), R(1)
    (1, 1)
    """
    for x in range(bound):
        ensure(Rc(x) > 0, x)
    return bound


@theorem("R_jump_iff", "Theorem 6: the jump rule")
def check_R_jump_iff(bound: int = BOUND) -> int:
    """``R_jump_iff`` (**Theorem 6**): ``R(x+1) ≠ R(x)`` exactly when ``x + 1``
    is odd, greater than 1, and not prime: the odd composites.

    Checked for all ``x < bound``.

    >>> [x + 1 for x in range(40) if R(x + 1) != R(x)]
    [9, 15, 21, 25, 27, 33, 35, 39]
    """
    for x in range(bound):
        m = x + 1
        ensure((Rc(m) != Rc(x)) == (m % 2 == 1 and 1 < m and not Prime(m)), x)
    return bound


@theorem("jump_examples", "Theorem 6: the jump rule")
def check_jump_examples() -> int:
    """``jump_examples``: jumps at 9, 15, 21, 25, 27 by 3, 15, 21, 5, 9; no jump
    at the primes 11, 13, 17, 19, 23.

    >>> R(25) // R(24), R(27) // R(26)
    (5, 9)
    """
    for m, f in ((9, 3), (15, 15), (21, 21), (25, 5), (27, 9)):
        ensure(Rc(m) == Rc(m - 1) * f, m)
    for p in (11, 13, 17, 19, 23):
        ensure(Rc(p) == Rc(p - 1), p)
    return 10
