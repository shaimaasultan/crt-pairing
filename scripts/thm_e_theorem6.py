"""Checks for CRT.lean §13, Theorem 6: the jump rule, i.e. how
``R(x) = g(x) / oddLcm(x)`` changes from ``x`` to ``x + 1``.

* ``x + 1`` even, or an odd prime: ``R`` does not change.
* ``x + 1 = qᴱ``, an odd prime power with ``E ≥ 2``: ``R`` gains ``q^(E-1)``.
* ``x + 1`` odd and not a prime power: ``R`` gains ``x + 1``.
So ``R`` jumps exactly at the odd composites (``R_jump_iff``).

Where each prime enters ``R``: an odd prime ``P`` divides ``R(x)`` exactly when
``x ≥ 3P`` (``prime_dvd_R_iff``), so it first appears at the odd composite
``3P``, not at ``P``; and a new prime enters ``R`` only at such a step
(``R_new_prime``). Hence ``R x`` has ``oddPrimeCount(x // 3)`` distinct
prime factors (``primeCountR_eq``): the odd-prime staircase, read at ``x / 3``.

34 theorems. ``prime_enters_ratio`` is Theorem 7 of the paper (Appendix D) and
``primeCountR_eq`` is Theorem 8. Run them with ``python verify_all.py --module thm_e_theorem6``.
"""

from __future__ import annotations

from functools import lru_cache
from math import gcd

from crt_defs import (N, OddPrime, Prime, R, e, oddLcm, oddPrimeCount, primeCountR,
                      primeCountRPow, prodTo, sumTo, waitingCount)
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


# ---------------------------------------------------------------------------
# Where each prime enters the ratio


@theorem("le_sumTo", "Theorem 6: where primes enter R")
def check_le_sumTo(bound: int = 30) -> int:
    """``le_sumTo``: ``i < n → f i ≤ sumTo f n`` (for nonnegative ``f``).

    >>> sumTo(lambda i: i * i, 4)
    14
    """
    cases = 0
    for f in (lambda i: i, lambda i: i * i, lambda i: (7 * i) % 5, lambda i: 3):
        for n in range(bound):
            for i in range(n):
                ensure(f(i) <= sumTo(f, n), (n, i))
                cases += 1
    return cases


@theorem("e_pos", "Theorem 6: where primes enter R")
def check_e_pos(bound: int = BOUND) -> int:
    """``e_pos``: ``1 < p → 3p ≤ x → 0 < e p x``.

    >>> e(3, 8), e(3, 9)
    (0, 1)
    """
    cases = 0
    for p in range(2, bound // 3 + 1):
        for x in range(3 * p, bound):
            ensure(e(p, x) > 0, (p, x))
            cases += 1
    return cases


@theorem("prime_dvd_R", "Theorem 6: where primes enter R")
def check_prime_dvd_R(bound: int = BOUND) -> int:
    """``prime_dvd_R``: a prime ``q`` dividing ``R x`` is odd, with ``e q x > 0``.

    >>> [q for q in range(2, 30) if Prime(q) and R(29) % q == 0]
    [3, 5, 7]
    """
    cases = 0
    for x in range(bound):
        r = Rc(x)
        for q in range(2, x + 2):
            if Prime(q) and r % q == 0:
                ensure(OddPrime(q) and e(q, x) > 0, (q, x))
                cases += 1
    return cases


@theorem("prime_dvd_R_iff", "Theorem 6: where primes enter R")
def check_prime_dvd_R_iff(bound: int = BOUND) -> int:
    """``prime_dvd_R_iff``: for an odd prime ``P``, ``P ∣ R x ↔ 3P ≤ x``.

    Checked for every odd prime ``P < bound`` and ``x < bound``.

    >>> [x for x in range(40) if R(x) % 7 == 0][:3]
    [21, 22, 23]
    """
    cases = 0
    for P in range(3, bound, 2):
        if not OddPrime(P):
            continue
        for x in range(bound):
            ensure((Rc(x) % P == 0) == (3 * P <= x), (P, x))
            cases += 1
    return cases


@theorem("prime_enters_R", "Theorem 6: where primes enter R")
def check_prime_enters_R(bound: int = BOUND) -> int:
    """``prime_enters_R``: an odd prime ``P`` divides neither ``R P`` nor
    ``R (3P − 1)``, divides ``R (3P)``, and ``R`` jumps at ``3P``.

    >>> [(P, 3 * P) for P in (3, 5, 7, 11)]
    [(3, 9), (5, 15), (7, 21), (11, 33)]
    """
    cases = 0
    for P in range(3, bound // 3 + 1, 2):
        if OddPrime(P):
            m = 3 * P
            ensure(Rc(P) % P != 0 and Rc(m - 1) % P != 0, P)
            ensure(Rc(m) % P == 0 and Rc(m) != Rc(m - 1), P)
            cases += 1
    return cases


@theorem("R_new_prime", "Theorem 6: where primes enter R")
def check_R_new_prime(bound: int = BOUND) -> int:
    """``R_new_prime``: if a prime ``q`` divides ``R (x+1)`` but not ``R x``,
    then ``q`` is odd and ``x + 1 = 3q``.

    The steps where a new prime enters, below 60:

    >>> [(x + 1, q) for x in range(59) for q in range(2, x + 2)
    ...  if Prime(q) and R(x + 1) % q == 0 and R(x) % q != 0]
    [(9, 3), (15, 5), (21, 7), (33, 11), (39, 13), (51, 17), (57, 19)]
    """
    cases = 0
    for x in range(bound - 1):
        for q in range(2, x + 2):
            if Prime(q) and Rc(x + 1) % q == 0 and Rc(x) % q != 0:
                ensure(q % 2 == 1 and x + 1 == 3 * q, (q, x))
                cases += 1
    return cases


# ---------------------------------------------------------------------------
# The prime staircase of the ratio


@theorem("prime_enters_ratio", "Theorem 6: where primes enter R")
def check_prime_enters_ratio(bound: int = 120) -> int:
    """``prime_enters_ratio``: Theorem 7 of the paper, all three parts together.

    >>> [P for P in range(3, 30) if OddPrime(P) and R(3 * P) % P == 0 and R(3 * P - 1) % P]
    [3, 5, 7, 11, 13, 17, 19, 23, 29]
    """
    cases = 0
    Rs = [Rc(x) for x in range(3 * bound + 1)]
    for P in range(bound):
        if not OddPrime(P):
            continue
        for x in range(3 * bound + 1):
            ensure((Rs[x] % P == 0) == (3 * P <= x), (P, x))
            cases += 1
        ensure(Rs[P] % P != 0 and Rs[3 * P - 1] % P != 0 and Rs[3 * P] % P == 0
               and Rs[3 * P] != Rs[3 * P - 1], P)
    for x in range(3 * bound):
        for q in range(x + 2):
            if Prime(q) and Rs[x + 1] % q == 0 and Rs[x] % q != 0:
                ensure(q % 2 == 1 and x + 1 == 3 * q, (q, x))
                cases += 1
    return cases


@theorem("sumTo_extend_zero", "Theorem 6: where primes enter R")
def check_sumTo_extend_zero(bound: int = 30) -> int:
    """``sumTo_extend_zero``: extending a sum over zero terms does not change it.

    >>> f = lambda i: i if i < 5 else 0
    >>> sumTo(f, 5), sumTo(f, 12)
    (10, 10)
    """
    cases = 0
    for m in range(bound):
        f = lambda i, m=m: (3 * i + 1) if i < m else 0
        for n in range(m, bound):
            ensure(sumTo(f, n) == sumTo(f, m), (m, n))
            cases += 1
    return cases


@theorem("primeCountR_eq", "Theorem 6: where primes enter R")
def check_primeCountR_eq(bound: int = BOUND) -> int:
    """``primeCountR_eq``: ``R x`` has ``oddPrimeCount(x / 3)`` distinct primes.

    >>> [x for x in range(1, 60) if primeCountR(x) != primeCountR(x - 1)]
    [9, 15, 21, 33, 39, 51, 57]
    """
    for x in range(bound):
        r = Rc(x)
        count = sum(1 for p in range(x + 1) if Prime(p) and r % p == 0)
        ensure(count == oddPrimeCount(x // 3), x)
    return bound


@theorem("staircase_examples", "Theorem 6: where primes enter R")
def check_staircase_examples() -> int:
    """``staircase_examples``: 24 odd primes up to 97, 10 up to 33.

    >>> oddPrimeCount(97), oddPrimeCount(33)
    (24, 10)
    """
    ensure(oddPrimeCount(97) == 24 and oddPrimeCount(33) == 10, "97, 33")
    ensure(oddPrimeCount(2) == 0 and oddPrimeCount(3) == 1 and oddPrimeCount(5) == 2, "2, 3, 5")
    return 5


# ---------------------------------------------------------------------------
# Higher staircases: 5P, 7P, ...
# ---------------------------------------------------------------------------

HIGH = 160


@theorem("pow_dvd_R_iff_le_e", "Theorem 6: where primes enter R")
def check_pow_dvd_R_iff_le_e(bound: int = HIGH) -> int:
    """``pow_dvd_R_iff_le_e``: for an odd prime ``P``, ``P^j ∣ R x ↔ j ≤ e P x``.

    >>> R(15) % 9 == 0, e(3, 15)
    (True, 2)
    """
    count = 0
    for x in range(bound):
        r = R(x)
        for P in range(3, x + 3):
            if not OddPrime(P):
                continue
            for j in range(6):
                ensure((r % P ** j == 0) == (j <= e(P, x)), x, P, j)
                count += 1
    return count


@theorem("e_eq_first", "Theorem 6: where primes enter R")
def check_e_eq_first(bound: int = HIGH) -> int:
    """``e_eq_first``: for ``1 ≤ x < 3p²``, ``e p x = N p 1 x - 1``."""
    count = 0
    for p in range(2, 40):
        for x in range(1, min(bound, 3 * p * p)):
            ensure(e(p, x) == max(N(p, 1, x) - 1, 0), p, x)
            count += 1
    return count


@theorem("first_le_e", "Theorem 6: where primes enter R")
def check_first_le_e(bound: int = HIGH) -> int:
    """``first_le_e``: for ``x ≥ 1``, ``N p 1 x - 1 ≤ e p x``."""
    count = 0
    for p in range(0, 30):
        for x in range(1, bound):
            ensure(max(N(p, 1, x) - 1, 0) <= e(p, x), p, x)
            count += 1
    return count


@theorem("pow_dvd_R_iff", "Theorem 6: where primes enter R")
def check_pow_dvd_R_iff(bound: int = HIGH) -> int:
    """``pow_dvd_R_iff``: for an odd prime ``P``, ``1 ≤ j`` and ``2j + 1 ≤ 3P``,
    ``P^j ∣ R x ↔ (2j + 1)P ≤ x``.

    >>> [x for x in range(40) if R(x) % 27 == 0][:1]
    [21]
    """
    count = 0
    for x in range(bound):
        r = R(x)
        for P in range(3, bound):
            if not OddPrime(P):
                continue
            for j in range(1, 9):
                if 2 * j + 1 <= 3 * P:
                    ensure((r % P ** j == 0) == ((2 * j + 1) * P <= x), x, P, j)
                    count += 1
    return count


@theorem("sq_dvd_R_iff", "Theorem 6: where primes enter R")
def check_sq_dvd_R_iff(bound: int = HIGH) -> int:
    """``sq_dvd_R_iff``: ``P² ∣ R x ↔ 5P ≤ x``."""
    count = 0
    for x in range(bound):
        r = R(x)
        for P in range(3, bound):
            if OddPrime(P):
                ensure((r % (P * P) == 0) == (5 * P <= x), x, P)
                count += 1
    return count


@theorem("cube_dvd_R_iff", "Theorem 6: where primes enter R")
def check_cube_dvd_R_iff(bound: int = HIGH) -> int:
    """``cube_dvd_R_iff``: ``P³ ∣ R x ↔ 7P ≤ x``."""
    count = 0
    for x in range(bound):
        r = R(x)
        for P in range(3, bound):
            if OddPrime(P):
                ensure((r % P ** 3 == 0) == (7 * P <= x), x, P)
                count += 1
    return count


@theorem("primeCountRPow_eq", "Theorem 6: where primes enter R")
def check_primeCountRPow_eq(bound: int = HIGH) -> int:
    """``primeCountRPow_eq``: for ``1 ≤ j ≤ 4``,
    ``primeCountRPow j x = oddPrimeCount(x // (2j + 1))``.

    >>> [primeCountRPow(j, 100) for j in (1, 2, 3, 4)]
    [10, 7, 5, 4]
    """
    count = 0
    for x in range(bound):
        for j in range(1, 5):
            ensure(primeCountRPow(j, x) == oddPrimeCount(x // (2 * j + 1)), x, j)
            count += 1
    return count


@theorem("staircase5_eq", "Theorem 6: where primes enter R")
def check_staircase5_eq(bound: int = HIGH) -> int:
    """``staircase5_eq``: ``primeCountRPow 2 x = oddPrimeCount(x // 5)``."""
    for x in range(bound):
        ensure(primeCountRPow(2, x) == oddPrimeCount(x // 5), x)
    return bound


@theorem("staircase7_eq", "Theorem 6: where primes enter R")
def check_staircase7_eq(bound: int = HIGH) -> int:
    """``staircase7_eq``: ``primeCountRPow 3 x = oddPrimeCount(x // 7)``."""
    for x in range(bound):
        ensure(primeCountRPow(3, x) == oddPrimeCount(x // 7), x)
    return bound


@theorem("higher_staircase_examples", "Theorem 6: where primes enter R")
def check_higher_staircase_examples() -> int:
    """``higher_staircase_examples``: ``R 14 = 3``, ``R 15 = 45``, ``R 20 = 45``,
    ``R 21 = 945``; the staircases at 100 stand at 10, 7, 5."""
    ensure(R(14) == 3 and R(15) == 45 and R(20) == 45 and R(21) == 945)
    ensure(oddPrimeCount(100 // 3) == 10 and oddPrimeCount(100 // 5) == 7
           and oddPrimeCount(100 // 7) == 5)
    return 1


# ---------------------------------------------------------------------------
# The vertical gap between the staircases


def _odd_primes(n: int) -> list:
    return [p for p in range(3, n + 1) if OddPrime(p)]


@theorem("oddPrimeCount_eq_primeCountR_add_waiting", "Theorem 6: where primes enter R")
def check_gap(bound: int = BOUND) -> int:
    """``oddPrimeCount_eq_primeCountR_add_waiting``: the gap counts waiting primes.

    >>> [(oddPrimeCount(x), primeCountR(x), waitingCount(x)) for x in (11, 53)]
    [(4, 1, 3), (15, 6, 9)]
    """
    for x in range(bound):
        ensure(oddPrimeCount(x) == primeCountR(x) + waitingCount(x), x)
    return bound


@theorem("next_prime_enters", "Theorem 6: where primes enter R")
def check_next_prime_enters(bound: int = 150) -> int:
    """``next_prime_enters``: the smallest odd prime above ``x / 3`` enters next, at 3Q.

    >>> x = 53; Q = min(p for p in _odd_primes(60) if p > x // 3); Q, 3 * Q
    (19, 57)
    """
    cases = 0
    ps = _odd_primes(bound)
    for x in range(bound):
        Q = min(p for p in ps if p > x // 3)
        base = primeCountR(x)
        for y in range(x, 3 * Q):
            ensure(primeCountR(y) == base, (x, y))
            cases += 1
        ensure(primeCountR(3 * Q) == base + 1, (x, "3Q"))
        ensure(Rc(x) % Q != 0 and Rc(3 * Q) % Q == 0, (x, "Q"))
    return cases


@theorem("waiting_prime_check", "Theorem 6: where primes enter R")
def check_waiting_prime(bound: int = 10000) -> int:
    """``waiting_prime_check``: for ``3 ≤ x < 10000`` an odd prime lies in ``(x/3, x]``.

    >>> [x for x in range(3, 200) if not any(x // 3 < p for p in _odd_primes(x))]
    []
    """
    ps = _odd_primes(bound)
    for x in range(3, bound):
        largest = max(p for p in ps if p <= x)
        ensure(x // 3 < largest, x)
    return bound - 3


@theorem("next_entry_soon_check", "Theorem 6: where primes enter R")
def check_next_entry_soon(bound: int = 2000) -> int:
    """``next_entry_soon_check``: for odd primes ``30 < P < 2000``, some odd prime ``Q``
    has ``P < 3Q`` and ``12Q < 5P``, so the next entry comes before ``1.25 P``.

    >>> [P for P in _odd_primes(200) if P > 30 and not any(P < 3 * Q and 12 * Q < 5 * P for Q in _odd_primes(P))]
    []
    """
    ps = _odd_primes(bound)
    cases = 0
    for P in ps:
        if 30 < P < bound:
            ensure(any(Q < P and P < 3 * Q and 12 * Q < 5 * P for Q in ps), P)
            cases += 1
    return cases
