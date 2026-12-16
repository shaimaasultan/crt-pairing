"""Checks for Theorem 10 of the paper (Appendix D): the higher staircases.

Theorem 7 says when an odd prime ``P`` first divides the ratio
``R(x) = g(x) / oddLcm(x)``: at ``x = 3P``. Theorem 10 says when its higher
powers do. The odd multiples of ``P`` are ``P, 3P, 5P, 7P, …``; the first only
joins the lcm, and each later one adds one more factor ``P`` to the ratio:

* ``P^j ∣ R x ↔ (2j + 1)P ≤ x``, whenever ``2j + 1 ≤ 3P`` (``pow_dvd_R_iff``);
* so ``P² ∣ R x ↔ 5P ≤ x`` (``sq_dvd_R_iff``) and ``P³ ∣ R x ↔ 7P ≤ x``
  (``cube_dvd_R_iff``), for every odd prime ``P``;
* counting, for ``1 ≤ j ≤ 4`` the primes ``p`` with ``p^j ∣ R x`` number
  ``oddPrimeCount(x // (2j + 1))`` (``primeCountRPow_eq``): the odd-prime
  staircase stretched three, five, seven or nine times (``staircase5_eq``,
  ``staircase7_eq``).

The proof reads the exponent from Theorem 5: ``P^j ∣ R x ↔ j ≤ e P x``
(``pow_dvd_R_iff_le_e``), and below ``3P²`` only the first term of
``e P x`` counts (``e_eq_first``), while it is always a lower bound
(``first_le_e``).

Corollary D1: between ``(2j + 1)P`` and ``(2j + 3)P`` the exponent stands still
at ``j`` (``e_eq_of_plateau``), so each power lasts exactly ``P`` odd numbers
(``e_plateau_odd``).

13 theorems. Run them with ``python verify_all.py --module thm_j_higher_staircases``.
Run this file directly to print the staircases and where the pattern stops::

    python scripts/thm_j_higher_staircases.py
"""

from __future__ import annotations

from functools import lru_cache

from crt_defs import N, OddPrime, R, e, oddPrimeCount, primeCountRPow
from registry import ensure, theorem

SECTION = "Theorem 10: the higher staircases"
HIGH = 160


@lru_cache(maxsize=None)
def Rc(x: int) -> int:
    """``R(x)``, cached (each check reads it for many primes)."""
    return R(x)


def odd_primes(n: int) -> list:
    """The odd primes up to ``n``.

    >>> odd_primes(20)
    [3, 5, 7, 11, 13, 17, 19]
    """
    return [p for p in range(3, n + 1, 2) if OddPrime(p)]


def valuation(p: int, n: int) -> int:
    """The exponent of ``p`` in ``n ≥ 1``, by repeated division.

    It does not use ``e``, so it gives an independent reading of ``R``.

    >>> valuation(3, 945), valuation(5, 945), valuation(7, 945)
    (3, 1, 1)
    """
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def entry_point(P: int, j: int, limit: int = 10 ** 4) -> int:
    """The first ``x`` with ``P^j ∣ R x``: ``(2j + 1)P`` while ``2j + 1 ≤ 3P``.

    >>> [entry_point(3, j) for j in (1, 2, 3, 4)]
    [9, 15, 21, 27]
    >>> [entry_point(7, j) for j in (1, 2, 3)]
    [21, 35, 49]
    """
    x = 0
    while e(P, x) < j:
        x += 1
        if x > limit:
            raise ValueError("no entry below limit")
    return x


# ---------------------------------------------------------------------------
# The exponent of P in R(x)
# ---------------------------------------------------------------------------


@theorem("pow_dvd_R_iff_le_e", SECTION)
def check_pow_dvd_R_iff_le_e(bound: int = HIGH) -> int:
    """``pow_dvd_R_iff_le_e``: for an odd prime ``P``, ``P^j ∣ R x ↔ j ≤ e P x``.

    So ``e P x`` is exactly the exponent of ``P`` in ``R x``. Checked for
    ``x < bound``, every odd prime ``P ≤ x + 2`` and ``j ≤ 5``, and against the
    exponent found by division.

    >>> Rc(15) % 9 == 0, e(3, 15)
    (True, 2)
    """
    count = 0
    for x in range(bound):
        r = Rc(x)
        for P in odd_primes(x + 2):
            ensure(valuation(P, r) == e(P, x), x, P)
            for j in range(6):
                ensure((r % P ** j == 0) == (j <= e(P, x)), x, P, j)
                count += 1
    return count


@theorem("e_eq_first", SECTION)
def check_e_eq_first(bound: int = HIGH) -> int:
    """``e_eq_first``: for ``p > 1`` and ``1 ≤ x < 3p²``, ``e p x = N p 1 x - 1``.

    Below ``3p²`` no odd multiple of ``p²`` other than ``p²`` itself fits, so
    only the first term of the sum counts. Checked for ``2 ≤ p < 40``.

    >>> e(5, 74), N(5, 1, 74) - 1
    (6, 6)
    """
    count = 0
    for p in range(2, 40):
        for x in range(1, min(bound, 3 * p * p)):
            ensure(e(p, x) == max(N(p, 1, x) - 1, 0), p, x)
            count += 1
    return count


@theorem("first_le_e", SECTION)
def check_first_le_e(bound: int = HIGH) -> int:
    """``first_le_e``: for ``x ≥ 1``, ``N p 1 x - 1 ≤ e p x``.

    The first term is always a lower bound; at ``x = 27 = 3³`` the bound is
    strict, since ``3²`` adds a term of its own.

    >>> N(3, 1, 27) - 1, e(3, 27)
    (4, 5)
    """
    count = 0
    for p in range(0, 30):
        for x in range(1, bound):
            ensure(max(N(p, 1, x) - 1, 0) <= e(p, x), p, x)
            count += 1
    return count


# ---------------------------------------------------------------------------
# Theorem 10: P^j enters at (2j + 1)P
# ---------------------------------------------------------------------------


@theorem("pow_dvd_R_iff", SECTION)
def check_pow_dvd_R_iff(bound: int = HIGH) -> int:
    """``pow_dvd_R_iff``: for an odd prime ``P``, ``1 ≤ j`` and ``2j + 1 ≤ 3P``,
    ``P^j ∣ R x ↔ (2j + 1)P ≤ x``.

    Checked for ``x < bound``, odd primes ``P < bound`` and ``j ≤ 8``.

    >>> [x for x in range(40) if Rc(x) % 27 == 0][:1]
    [21]
    """
    count = 0
    for x in range(bound):
        r = Rc(x)
        for P in odd_primes(bound - 1):
            for j in range(1, 9):
                if 2 * j + 1 <= 3 * P:
                    ensure((r % P ** j == 0) == ((2 * j + 1) * P <= x), x, P, j)
                    count += 1
    return count


@theorem("sq_dvd_R_iff", SECTION)
def check_sq_dvd_R_iff(bound: int = HIGH) -> int:
    """``sq_dvd_R_iff``: for every odd prime ``P``, ``P² ∣ R x ↔ 5P ≤ x``.

    >>> [x for x in range(60) if Rc(x) % 25 == 0][:1]
    [25]
    """
    count = 0
    for x in range(bound):
        r = Rc(x)
        for P in odd_primes(bound - 1):
            ensure((r % (P * P) == 0) == (5 * P <= x), x, P)
            count += 1
    return count


@theorem("cube_dvd_R_iff", SECTION)
def check_cube_dvd_R_iff(bound: int = HIGH) -> int:
    """``cube_dvd_R_iff``: for every odd prime ``P``, ``P³ ∣ R x ↔ 7P ≤ x``.

    >>> [x for x in range(60) if Rc(x) % 343 == 0][:1]
    [49]
    """
    count = 0
    for x in range(bound):
        r = Rc(x)
        for P in odd_primes(bound - 1):
            ensure((r % P ** 3 == 0) == (7 * P <= x), x, P)
            count += 1
    return count


# ---------------------------------------------------------------------------
# The staircases
# ---------------------------------------------------------------------------


@theorem("primeCountRPow_eq", SECTION)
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


@theorem("staircase5_eq", SECTION)
def check_staircase5_eq(bound: int = HIGH) -> int:
    """``staircase5_eq``: ``primeCountRPow 2 x = oddPrimeCount(x // 5)``, the
    staircase stepping at 15, 25, 35, 55, …

    >>> [x for x in range(1, 60) if primeCountRPow(2, x) > primeCountRPow(2, x - 1)]
    [15, 25, 35, 55]
    """
    for x in range(bound):
        ensure(primeCountRPow(2, x) == oddPrimeCount(x // 5), x)
    return bound


@theorem("staircase7_eq", SECTION)
def check_staircase7_eq(bound: int = HIGH) -> int:
    """``staircase7_eq``: ``primeCountRPow 3 x = oddPrimeCount(x // 7)``, the
    staircase stepping at 21, 35, 49, 77, …

    >>> [x for x in range(1, 80) if primeCountRPow(3, x) > primeCountRPow(3, x - 1)]
    [21, 35, 49, 77]
    """
    for x in range(bound):
        ensure(primeCountRPow(3, x) == oddPrimeCount(x // 7), x)
    return bound


@theorem("higher_staircase_examples", SECTION)
def check_higher_staircase_examples() -> int:
    """``higher_staircase_examples``: ``R 14 = 3``, ``R 15 = 45``, ``R 20 = 45``,
    ``R 21 = 945``, and at ``x = 100`` the staircases stand at 10, 7 and 5.

    >>> R(14), R(15), R(20), R(21)
    (3, 45, 45, 945)
    """
    ensure(R(14) == 3 and R(15) == 45 and R(20) == 45 and R(21) == 945)
    ensure(oddPrimeCount(100 // 3) == 10 and oddPrimeCount(100 // 5) == 7
           and oddPrimeCount(100 // 7) == 5)
    return 1


# ---------------------------------------------------------------------------
# Corollary D1: how long each power stays
# ---------------------------------------------------------------------------


@theorem("e_eq_of_plateau", SECTION)
def check_e_eq_of_plateau(bound: int = 400) -> int:
    """``e_eq_of_plateau`` (Corollary D1): for an odd prime ``P`` and ``1 ≤ j``
    with ``2j + 3 ≤ 3P``, ``e P x = j`` when ``(2j + 1)P ≤ x < (2j + 3)P``.

    Checked for every such ``P``, ``j`` and ``x`` below ``bound``, and against
    the exponent found by dividing ``R x``.

    >>> [e(5, x) for x in range(15, 26)]
    [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2]
    """
    count = 0
    for P in odd_primes(bound):
        j = 1
        while 2 * j + 3 <= 3 * P and (2 * j + 1) * P < bound:
            for x in range((2 * j + 1) * P, min((2 * j + 3) * P, bound)):
                ensure(e(P, x) == j, P, j, x)
                if x < 120:
                    ensure(valuation(P, Rc(x)) == j, P, j, x)
                count += 1
            j += 1
    return count


@theorem("e_plateau_odd", SECTION)
def check_e_plateau_odd(bound: int = 60) -> int:
    """``e_plateau_odd``: for ``k < P``, ``e P ((2j + 1)P + 2k) = j``, so each
    power of ``P`` lasts exactly ``P`` odd numbers.

    >>> [7 * 3 + 2 * k for k in range(7)], [e(7, 21 + 2 * k) for k in range(7)]
    ([21, 23, 25, 27, 29, 31, 33], [1, 1, 1, 1, 1, 1, 1])
    """
    count = 0
    for P in odd_primes(bound):
        for j in range(1, 9):
            if 2 * j + 3 > 3 * P:
                break
            for k in range(P):
                ensure(e(P, (2 * j + 1) * P + 2 * k) == j, P, j, k)
                count += 1
            if 2 * j + 5 <= 3 * P:  # the next power arrives on time (Theorem 10)
                ensure(e(P, (2 * j + 3) * P) == j + 1, P, j)
    return count


@theorem("e_plateau_examples", SECTION)
def check_e_plateau_examples() -> int:
    """``e_plateau_examples``: ``5`` has power 1 at 15, 17, 19, 21, 23 and power 2
    at 25; ``7`` has power 1 at 21 and 33 and power 2 at 35; ``3`` has power 1
    at 9 and 13 and power 2 at 15.

    >>> e(5, 23), e(5, 25), e(7, 33), e(7, 35)
    (1, 2, 1, 2)
    """
    ensure(all(e(5, x) == 1 for x in (15, 17, 19, 21, 23)) and e(5, 25) == 2)
    ensure(e(7, 21) == 1 and e(7, 33) == 1 and e(7, 35) == 2)
    ensure(e(3, 9) == 1 and e(3, 13) == 1 and e(3, 15) == 2)
    return 1


def plateau_jumps(P: int) -> tuple:
    """While ``P`` keeps its first power (``3P ≤ x < 5P``): the jumps of ``R``
    (the odd composites there) and the primes there (no jump).

    The number of jumps is ``P`` minus the number of primes. For 5, 7, 11 it is
    2, 4, 6 (the previous prime minus one), but for 13 it is 7, not 10.

    >>> [len(plateau_jumps(P)[0]) for P in (5, 7, 11, 13)]
    [2, 4, 6, 7]
    >>> plateau_jumps(7)
    ([21, 25, 27, 33], [23, 29, 31])
    """
    odd = range(3 * P, 5 * P, 2)
    primes = [m for m in odd if OddPrime(m)]
    return [m for m in odd if not OddPrime(m)], primes


# ---------------------------------------------------------------------------
# Where the pattern stops (not a theorem: an illustration of the hypothesis)
# ---------------------------------------------------------------------------


def exceptions(max_j: int = 8, primes_up_to: int = 13) -> list:
    """The ``(P, j)`` where ``P^j`` enters before ``(2j + 1)P``.

    They are exactly the pairs with ``2j + 1 > 3P``: the hypothesis of
    ``pow_dvd_R_iff`` is needed. At ``27 = 3³`` the ratio gains ``3²`` at once,
    so ``3⁵`` enters at 27, before 33; and ``5⁸`` enters at ``75 = 3 · 5²``, before 85.

    >>> exceptions()
    [(3, 5, 27, 33), (3, 6, 33, 39), (3, 7, 39, 45), (3, 8, 45, 51), (5, 8, 75, 85)]
    >>> all(2 * j + 1 > 3 * P for P, j, _, _ in exceptions())
    True
    """
    out = []
    for P in odd_primes(primes_up_to):
        for j in range(1, max_j + 1):
            first = entry_point(P, j)
            if first != (2 * j + 1) * P:
                out.append((P, j, first, (2 * j + 1) * P))
    return out


def main() -> None:
    print("Where each power of P enters R(x)  (Theorem 10: at (2j + 1)P)")
    print(f"{'P':>4} {'lcm':>5} {'P':>5} {'P^2':>5} {'P^3':>5} {'P^4':>5}")
    for P in odd_primes(23):
        row = [entry_point(P, j) for j in range(1, 5)]
        print(f"{P:>4} {P:>5} " + " ".join(f"{v:>5}" for v in row))
    print()
    print("The staircases: primes p with p^j | R(x) = oddPrimeCount(x // (2j + 1))")
    print(f"{'x':>5} {'odd primes':>11} {'j=1 (3P)':>9} {'j=2 (5P)':>9} {'j=3 (7P)':>9}")
    for x in (10, 25, 50, 100, 150):
        cols = [primeCountRPow(j, x) for j in (1, 2, 3)]
        print(f"{x:>5} {oddPrimeCount(x):>11} " + " ".join(f"{v:>9}" for v in cols))
    print()
    print("Corollary D1: P keeps its first power for P odd steps (3P to 5P - 2)")
    print(f"{'P':>4} {'odd x':>6} {'jumps':>6} {'primes':>7}")
    for P in odd_primes(23):
        jumps, primes = plateau_jumps(P)
        print(f"{P:>4} {P:>6} {len(jumps):>6} {len(primes):>7}")
    print()
    print("Where the pattern stops (2j + 1 > 3P): P, j, first x, (2j + 1)P")
    for P, j, first, pattern in exceptions():
        print(f"  {P}^{j} enters at {first}, before {pattern}")


if __name__ == "__main__":
    main()
