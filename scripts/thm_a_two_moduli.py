"""Checks for CRT.lean §1–§9: Bézout, Theorem 2, the 2 × 5 grid, digits.

29 theorems. Run them with ``python verify_all.py --module thm_a_two_moduli``,
or one with ``python verify_all.py crt_unique``.

Each function ``check_<name>`` tests the Lean theorem ``<name>`` on many
values and returns the number of cases checked. Its docstring gives the
statement, the range tested, and a worked example (a doctest).
"""

from __future__ import annotations

import random
from math import gcd, lcm

from crt_defs import crt, shrink, unpair25, xgcd
from lean_semantics import coprime, nmod
from registry import ensure, theorem

# ---------------------------------------------------------------- Bézout


@theorem("bezout", "Bézout's identity")
def check_bezout(bound: int = 60) -> int:
    """``bezout m n``: some integers ``x, y`` have ``x m + y n = gcd(m, n)``.

    Checked for all ``m, n < bound``, with the witness ``(x, y) = xgcd m n``.

    Example: ``gcd(240, 46) = 2 = -9 · 240 + 47 · 46``.

    >>> xgcd(240, 46)
    (-9, 47)
    """
    n_cases = 0
    for m in range(bound):
        for n in range(bound):
            x, y = xgcd(m, n)
            ensure(x * m + y * n == gcd(m, n), m, n)
            n_cases += 1
    return n_cases


# ---------------------------------------------------------------- §5


@theorem("idempotent_exists", "§5 idempotents")
def check_idempotent_exists(bound: int = 25) -> int:
    """``idempotent_exists a b h``: for coprime ``a, b`` some ``e`` has
    ``e ≡ 1 (mod a)`` and ``e ≡ 0 (mod b)``.

    Checked for all coprime ``a, b < bound`` (0 included), by searching ``e``.

    Example: for ``(a, b) = (2, 5)``, ``e = 5``.

    >>> 5 % 2, 5 % 5
    (1, 0)
    """
    n_cases = 0
    for a in range(bound):
        for b in range(bound):
            if not coprime(a, b):
                continue
            ensure(any(nmod(e, a) == nmod(1, a) and nmod(e, b) == 0
                       for e in range(a * b + 2)), a, b)
            n_cases += 1
    return n_cases


@theorem("crt_unique", "§5 Theorem 2")
def check_crt_unique(bound: int = 16) -> int:
    """``crt_unique h ha hb``: for coprime ``a, b``, if ``x ≡ y`` mod ``a`` and
    mod ``b``, then ``x ≡ y (mod a b)``.

    Checked for all coprime ``a, b < bound`` and all ``x, y < 3 bound``.

    Example: 17 and 7 agree mod 2 and mod 5, so they agree mod 10.

    >>> (17 % 2, 17 % 5, 17 % 10) == (7 % 2, 7 % 5, 7 % 10)
    True
    """
    n_cases = 0
    for a in range(bound):
        for b in range(bound):
            if not coprime(a, b):
                continue
            for x in range(3 * bound):
                for y in range(3 * bound):
                    if nmod(x, a) == nmod(y, a) and nmod(x, b) == nmod(y, b):
                        ensure(nmod(x, a * b) == nmod(y, a * b), a, b, x, y)
                        n_cases += 1
    return n_cases


@theorem("crt_exists", "§5 Theorem 2")
def check_crt_exists(bound: int = 14) -> int:
    """``crt_exists a b r s h``: for coprime ``a, b``, some ``x`` has
    ``x ≡ r (mod a)`` and ``x ≡ s (mod b)``.

    Checked for all coprime ``a, b < bound`` (0 included) and ``r, s < bound``,
    by searching ``x``.

    Example: ``x ≡ 1 (mod 2)``, ``x ≡ 2 (mod 5)`` is solved by 7.

    >>> crt(2, 5, 1, 2)
    7
    """
    n_cases = 0
    for a in range(bound):
        for b in range(bound):
            if not coprime(a, b):
                continue
            for r in range(bound):
                for s in range(bound):
                    ensure(any(nmod(x, a) == nmod(r, a) and nmod(x, b) == nmod(s, b)
                               for x in range(a * b + r + s + 1)), a, b, r, s)
                    n_cases += 1
    return n_cases


@theorem("crt_reconstruct", "§5 Theorem 2")
def check_crt_reconstruct(bound: int = 14) -> int:
    """``crt_reconstruct``: for coprime ``a, b`` with ``a b > 0``, exactly one
    ``x < a b`` has ``x ≡ r (mod a)`` and ``x ≡ s (mod b)``.

    Checked for coprime ``1 ≤ a, b < bound`` and ``r, s < bound``, by counting
    the solutions below ``a b``.

    Example: below 12, only 11 has remainders (2, 3) mod (3, 4).

    >>> [x for x in range(12) if x % 3 == 2 and x % 4 == 3]
    [11]
    """
    n_cases = 0
    for a in range(1, bound):
        for b in range(1, bound):
            if not coprime(a, b):
                continue
            for r in range(bound):
                for s in range(bound):
                    sols = [x for x in range(a * b)
                            if x % a == r % a and x % b == s % b]
                    ensure(len(sols) == 1, a, b, r, s, sols)
                    n_cases += 1
    return n_cases


# ---------------------------------------------------------------- §1–§3


@theorem("pairing_2_5_injective", "§1–§3 the 2 × 5 grid")
def check_pairing_2_5_injective() -> int:
    """``pairing_2_5_injective``: digits with the same remainders mod 2 and
    mod 5 are equal.

    Checked for all 100 pairs of digits.

    >>> len({(d % 2, d % 5) for d in range(10)})
    10
    """
    for d in range(10):
        for d2 in range(10):
            if d % 2 == d2 % 2 and d % 5 == d2 % 5:
                ensure(d == d2, d, d2)
    return 100


@theorem("pairing_2_5_surjective", "§1–§3 the 2 × 5 grid")
def check_pairing_2_5_surjective() -> int:
    """``pairing_2_5_surjective``: every pair ``(r, s)``, ``r < 2``, ``s < 5``,
    is the pair of remainders of some digit.

    Checked for all 10 pairs.

    >>> sorted((d % 2, d % 5) for d in range(10))[:3]
    [(0, 0), (0, 1), (0, 2)]
    """
    for r in range(2):
        for s in range(5):
            ensure(any(d % 2 == r and d % 5 == s for d in range(10)), r, s)
    return 10


@theorem("grid_rows", "§1–§3 the 2 × 5 grid")
def check_grid_rows() -> int:
    """``grid_rows``: the rows of Table 1 are ``(5·0 + 6c) % 10 = 0, 6, 2, 8, 4``
    and ``(5·1 + 6c) % 10 = 5, 1, 7, 3, 9``.

    >>> [(5 * 1 + 6 * c) % 10 for c in range(5)]
    [5, 1, 7, 3, 9]
    """
    ensure([(5 * 0 + 6 * c) % 10 for c in range(5)] == [0, 6, 2, 8, 4])
    ensure([(5 * 1 + 6 * c) % 10 for c in range(5)] == [5, 1, 7, 3, 9])
    return 2


@theorem("unpair_2_5", "§1–§3 the 2 × 5 grid")
def check_unpair_2_5() -> int:
    """``unpair_2_5``: every digit is ``(5 (d % 2) + 6 (d % 5)) % 10``.

    Checked for the ten digits.

    >>> (5 * (7 % 2) + 6 * (7 % 5)) % 10
    7
    """
    for d in range(10):
        ensure((5 * (d % 2) + 6 * (d % 5)) % 10 == d, d)
    return 10


@theorem("idempotents_2_5", "§1–§3 the 2 × 5 grid")
def check_idempotents_2_5() -> int:
    """``idempotents_2_5``: 5 is (1, 0) and 6 is (0, 1) modulo (2, 5).

    >>> (5 % 2, 5 % 5, 6 % 2, 6 % 5)
    (1, 0, 0, 1)
    """
    ensure((5 % 2, 5 % 5, 6 % 2, 6 % 5) == (1, 0, 0, 1))
    return 1


# ---------------------------------------------------------------- §4


@theorem("unpair_3_4", "§4 the pair 3 and 4")
def check_unpair_3_4() -> int:
    """``unpair_3_4``: every digit is ``(4 (d % 3) + 9 (d % 4)) % 12``.

    >>> (4 * (8 % 3) + 9 * (8 % 4)) % 12
    8
    """
    for d in range(10):
        ensure((4 * (d % 3) + 9 * (d % 4)) % 12 == d, d)
    return 10


@theorem("idempotents_3_4", "§4 the pair 3 and 4")
def check_idempotents_3_4() -> int:
    """``idempotents_3_4``: 4 is (1, 0) and 9 is (0, 1) modulo (3, 4).

    >>> (4 % 3, 4 % 4, 9 % 3, 9 % 4)
    (1, 0, 0, 1)
    """
    ensure((4 % 3, 4 % 4, 9 % 3, 9 % 4) == (1, 0, 0, 1))
    return 1


# ---------------------------------------------------------------- §6


@theorem("pairs_2_4_collide", "§6 non-coprime moduli")
def check_pairs_2_4_collide() -> int:
    """``pairs_2_4_collide``: modulo 2 and 4 the ten digits give only 4 pairs.

    >>> sorted({(d % 2, d % 4) for d in range(10)})
    [(0, 0), (0, 2), (1, 1), (1, 3)]
    """
    ensure(len({(d % 2, d % 4) for d in range(10)}) == 4)
    return 1


@theorem("crt_fails_2_4", "§6 non-coprime moduli")
def check_crt_fails_2_4() -> int:
    """``crt_fails_2_4``: 1 and 5 agree mod 2 and mod 4, yet differ.

    >>> (1 % 2, 1 % 4) == (5 % 2, 5 % 4)
    True
    """
    ensure(1 % 2 == 5 % 2 and 1 % 4 == 5 % 4 and 1 != 5)
    return 1


@theorem("determined_mod_lcm", "§6 non-coprime moduli")
def check_determined_mod_lcm(bound: int = 14) -> int:
    """``determined_mod_lcm``: if ``x ≡ y`` mod ``a`` and mod ``b`` then
    ``x ≡ y (mod lcm(a, b))``, for any ``a, b``.

    Checked for all ``a, b < bound`` (0 included) and ``x, y < 3 bound``.

    Example: 1 and 5 agree mod 2 and 4, and mod lcm = 4.

    >>> 1 % 4 == 5 % 4
    True
    """
    n_cases = 0
    for a in range(bound):
        for b in range(bound):
            L = lcm(a, b)
            for x in range(3 * bound):
                for y in range(3 * bound):
                    if nmod(x, a) == nmod(y, a) and nmod(x, b) == nmod(y, b):
                        ensure(nmod(x, L) == nmod(y, L), a, b, x, y)
                        n_cases += 1
    return n_cases


# ---------------------------------------------------------------- §7


@theorem("recover_2_5", "§7 back to digits")
def check_recover_2_5(trials: int = 2000) -> int:
    """``recover_2_5 ds``: ``unpair25 (shrink 2 ds) (shrink 5 ds) = ds`` for
    every list of digits.

    Checked on the empty list and ``trials`` random lists of up to 12 digits.

    >>> unpair25(shrink(2, [2, 6, 8, 8]), shrink(5, [2, 6, 8, 8]))
    [2, 6, 8, 8]
    """
    rng = random.Random(0)
    ensure(unpair25(shrink(2, []), shrink(5, [])) == [])
    for _ in range(trials):
        ds = [rng.randrange(10) for _ in range(rng.randrange(13))]
        ensure(unpair25(shrink(2, ds), shrink(5, ds)) == ds, ds)
    return trials + 1


@theorem("example_2688", "§7 back to digits")
def check_example_2688() -> int:
    """``example_2688``: 2688 shrinks to 0000 (mod 2) and 2133 (mod 5), and
    those two rebuild 2688.

    >>> shrink(2, [2, 6, 8, 8]), shrink(5, [2, 6, 8, 8])
    ([0, 0, 0, 0], [2, 1, 3, 3])
    """
    ensure(shrink(2, [2, 6, 8, 8]) == [0, 0, 0, 0])
    ensure(shrink(5, [2, 6, 8, 8]) == [2, 1, 3, 3])
    ensure(unpair25([0, 0, 0, 0], [2, 1, 3, 3]) == [2, 6, 8, 8])
    return 3


def _digits_separated(a: int, b: int) -> bool:
    return all(d == d2 for d in range(10) for d2 in range(10)
               if nmod(d, a) == nmod(d2, a) and nmod(d, b) == nmod(d2, b))


@theorem("digits_determined_of_lcm", "§7 back to digits")
def check_digits_determined_of_lcm(bound: int = 40) -> int:
    """``digits_determined_of_lcm``: if ``lcm(a, b) ≥ 10``, the remainders mod
    ``a`` and ``b`` tell the ten digits apart.

    Checked for all ``a, b < bound`` with ``lcm(a, b) ≥ 10``.

    >>> from math import lcm; lcm(3, 4), len({(d % 3, d % 4) for d in range(10)})
    (12, 10)
    """
    n_cases = 0
    for a in range(bound):
        for b in range(bound):
            if lcm(a, b) >= 10:
                ensure(_digits_separated(a, b), a, b)
                n_cases += 1
    return n_cases


@theorem("digits_collide_of_lcm", "§7 back to digits")
def check_digits_collide_of_lcm(bound: int = 40) -> int:
    """``digits_collide_of_lcm``: if ``0 < lcm(a, b) < 10``, two different
    digits have the same remainders mod ``a`` and ``b``.

    Checked for all ``a, b < bound`` with ``0 < lcm(a, b) < 10``.

    Example: ``lcm(2, 3) = 6``, and 1, 7 collide.

    >>> (1 % 2, 1 % 3) == (7 % 2, 7 % 3)
    True
    """
    n_cases = 0
    for a in range(bound):
        for b in range(bound):
            if 0 < lcm(a, b) < 10:
                ensure(not _digits_separated(a, b), a, b)
                n_cases += 1
    return n_cases


@theorem("digits_determined_iff_lcm", "§7 back to digits")
def check_digits_determined_iff_lcm(bound: int = 40) -> int:
    """``digits_determined_iff_lcm``: for ``a, b > 0``, the digits are told
    apart mod ``a`` and ``b`` exactly when ``lcm(a, b) ≥ 10``.

    Checked for all ``1 ≤ a, b < bound``.

    >>> [(a, b) for a in range(1, 6) for b in range(a, 6)
    ...  if len({(d % a, d % b) for d in range(10)}) == 10]
    [(2, 5), (3, 4), (3, 5), (4, 5)]
    """
    n_cases = 0
    for a in range(1, bound):
        for b in range(1, bound):
            ensure(_digits_separated(a, b) == (lcm(a, b) >= 10), a, b)
            n_cases += 1
    return n_cases


@theorem("two_of_three", "§7 back to digits")
def check_two_of_three() -> int:
    """``two_of_three``: any two of 3, 4, 5 have lcm ≥ 10, but lcm(2, 3) < 10.

    >>> from math import lcm; lcm(3, 4), lcm(3, 5), lcm(4, 5), lcm(2, 3)
    (12, 15, 20, 6)
    """
    ensure(lcm(3, 4) >= 10 and lcm(3, 5) >= 10 and lcm(4, 5) >= 10
           and lcm(2, 3) < 10)
    return 1


@theorem("fails_2_3", "§7 back to digits")
def check_fails_2_3() -> int:
    """``fails_2_3``: 1 and 7 agree mod 2 and mod 3.

    >>> (1 % 2, 1 % 3), (7 % 2, 7 % 3)
    ((1, 1), (1, 1))
    """
    ensure(1 % 2 == 7 % 2 and 1 % 3 == 7 % 3)
    return 1


@theorem("single_shrink_ambiguous", "§7 back to digits")
def check_single_shrink_ambiguous() -> int:
    """``single_shrink_ambiguous``: one modulus alone (3, 4 or 5) loses digits:
    0 and 3, 0 and 4, 0 and 5 collide.

    >>> 0 % 3 == 3 % 3, 0 % 4 == 4 % 4, 0 % 5 == 5 % 5
    (True, True, True)
    """
    ensure(0 % 3 == 3 % 3 and 0 % 4 == 4 % 4 and 0 % 5 == 5 % 5)
    return 1


# ---------------------------------------------------------------- §8


@theorem("five_six", "§8 idempotents from 2 and 3")
def check_five_six() -> int:
    """``five_six``: 5 = 2 + 3, 6 = 2 · 3, and 6 - 5 = 1.

    >>> 2 + 3, 2 * 3
    (5, 6)
    """
    ensure(5 == 2 + 3 and 6 == 2 * 3 and 6 - 5 == 1)
    return 1


@theorem("unpair_2_5_from_2_3", "§8 idempotents from 2 and 3")
def check_unpair_2_5_from_2_3() -> int:
    """``unpair_2_5_from_2_3``: ``((2+3)(d % 2) + 2·3 (d % 5)) % 10 = d``.

    >>> ((2 + 3) * (9 % 2) + 2 * 3 * (9 % 5)) % 10
    9
    """
    for d in range(10):
        ensure(((2 + 3) * (d % 2) + 2 * 3 * (d % 5)) % 10 == d, d)
    return 10


@theorem("sum_prod_consecutive_unique", "§8 idempotents from 2 and 3")
def check_sum_prod_consecutive_unique(bound: int = 400) -> int:
    """``sum_prod_consecutive_unique``: ``a b = a + b + 1`` only for
    ``{a, b} = {2, 3}``.

    Checked for all ``a, b < bound``.

    >>> [(a, b) for a in range(50) for b in range(50) if a * b == a + b + 1]
    [(2, 3), (3, 2)]
    """
    for a in range(bound):
        for b in range(bound):
            if a * b == a + b + 1:
                ensure((a, b) in ((2, 3), (3, 2)), a, b)
    return bound * bound


# ---------------------------------------------------------------- §9


@theorem("idempotents_2_3_5", "§9 three moduli")
def check_idempotents_2_3_5() -> int:
    """``idempotents_2_3_5``: 15, 10, 6 are the idempotents for (2, 3, 5), and
    15 + 10 + 6 ≡ 1 (mod 30).

    >>> [(e % 2, e % 3, e % 5) for e in (15, 10, 6)]
    [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    """
    ensure((15 % 2, 15 % 3, 15 % 5) == (1, 0, 0))
    ensure((10 % 2, 10 % 3, 10 % 5) == (0, 1, 0))
    ensure((6 % 2, 6 % 3, 6 % 5) == (0, 0, 1))
    ensure((15 + 10 + 6) % 30 == 1)
    return 4


@theorem("reconstruct_2_3_5", "§9 three moduli")
def check_reconstruct_2_3_5() -> int:
    """``reconstruct_2_3_5``: every ``x < 30`` is
    ``(15 (x % 2) + 10 (x % 3) + 6 (x % 5)) % 30``.

    >>> (15 * (17 % 2) + 10 * (17 % 3) + 6 * (17 % 5)) % 30
    17
    """
    for x in range(30):
        ensure((15 * (x % 2) + 10 * (x % 3) + 6 * (x % 5)) % 30 == x, x)
    return 30


@theorem("example_2688_mod_30", "§9 three moduli")
def check_example_2688_mod_30() -> int:
    """``example_2688_mod_30``: 2688 has remainders (0, 0, 3) mod (2, 3, 5),
    which rebuild 18 = 2688 mod 30.

    >>> (2688 % 2, 2688 % 3, 2688 % 5), 2688 % 30
    ((0, 0, 3), 18)
    """
    ensure((2688 % 2, 2688 % 3, 2688 % 5) == (0, 0, 3))
    ensure((15 * 0 + 10 * 0 + 6 * 3) % 30 == 18 and 2688 % 30 == 18)
    return 2
