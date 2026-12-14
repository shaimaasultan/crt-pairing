"""Checks for CRT.lean §10–§12 and the computation of k: Theorem 4 (n moduli),
Theorem 3, ``xgcd``/``crt``/``crtList``, the ring isomorphism ℤ/ab ≅ ℤ/a × ℤ/b,
and the Appendix A idempotent checks.

32 theorems. Run them with ``python verify_all.py --module thm_b_n_moduli``.
"""

from __future__ import annotations

import random
from itertools import product as cartesian
from math import gcd, lcm

from crt_defs import (addP, crt, crtList, idemCheck, mulP, pair, prod,
                      tupleCount, xgcd)
from lean_semantics import coprime, emod, nmod
from registry import ensure, theorem


def pairwise_coprime(ms) -> bool:
    return all(coprime(ms[i], ms[j])
               for i in range(len(ms)) for j in range(i + 1, len(ms)))


def moduli_lists(top: int = 8, max_len: int = 3, positive: bool = False):
    """All lists of length ≤ max_len with entries < top (≥ 1 if positive)."""
    lo = 1 if positive else 0
    for k in range(max_len + 1):
        yield from (list(t) for t in cartesian(range(lo, top), repeat=k))


# ---------------------------------------------------------------- §11 Theorem 4


@theorem("coprime_prod", "§11 Theorem 4")
def check_coprime_prod(top: int = 9) -> int:
    """``coprime_prod``: if ``m`` is coprime to every entry of ``ms``, it is
    coprime to ``prod ms``.

    Checked for ``m < top`` and every list of up to 3 entries below ``top``.

    >>> from math import gcd; gcd(7, 2 * 3 * 5)
    1
    """
    n_cases = 0
    for m in range(top):
        for ms in moduli_lists(top):
            if all(coprime(m, n) for n in ms):
                ensure(coprime(m, prod(ms)), m, ms)
                n_cases += 1
    return n_cases


@theorem("crtList_unique", "§11 Theorem 4")
def check_crtList_unique(top: int = 7, xs: int = 70) -> int:
    """``crtList_unique``: for pairwise coprime ``ms``, numbers with the same
    remainders mod every ``mᵢ`` agree mod ``prod ms``.

    Checked for pairwise coprime lists of up to 3 entries below ``top``
    (0 included) and ``x, y < xs``.

    Example: 17 and 47 agree mod 2, 3, 5, so mod 30.

    >>> [17 % m for m in (2, 3, 5)] == [47 % m for m in (2, 3, 5)], 47 - 17
    (True, 30)
    """
    n_cases = 0
    for ms in moduli_lists(top):
        if not pairwise_coprime(ms):
            continue
        P = prod(ms)
        for x in range(xs):
            for y in range(x, xs):
                if all(nmod(x, m) == nmod(y, m) for m in ms):
                    ensure(nmod(x, P) == nmod(y, P), ms, x, y)
                    n_cases += 1
    return n_cases


@theorem("crtList_exists", "§11 Theorem 4")
def check_crtList_exists(top: int = 7) -> int:
    """``crtList_exists``: for pairwise coprime ``ms`` and any remainders
    ``r``, some ``x`` has ``x % ms[i] = r i % ms[i]`` for every ``i``.

    Checked for pairwise coprime lists of up to 3 entries below ``top``
    (0 included) and all remainder lists with entries ``< top``, by search.

    >>> crtList([3, 4, 5], [1, 2, 3])
    58
    """
    n_cases = 0
    for ms in moduli_lists(top):
        if not pairwise_coprime(ms):
            continue
        bound = prod([max(m, 1) for m in ms]) + len(ms) * top
        for rs in cartesian(range(top), repeat=len(ms)):
            ensure(any(all(nmod(x, m) == nmod(r, m) for m, r in zip(ms, rs))
                       for x in range(bound)), ms, rs)
            n_cases += 1
    return n_cases


# ---------------------------------------------------------------- §10 Theorem 3


@theorem("crt3_unique", "§10 Theorem 3")
def check_crt3_unique(top: int = 8, xs: int = 90) -> int:
    """``crt3_unique``: for pairwise coprime ``a, b, c``, agreement mod each
    gives agreement mod ``a b c``.

    Checked for pairwise coprime ``a, b, c < top`` and ``x, y < xs``.

    >>> (58 - 118) % 60
    0
    """
    n_cases = 0
    for a, b, c in cartesian(range(top), repeat=3):
        if not pairwise_coprime([a, b, c]):
            continue
        for x in range(0, xs, 3):
            for y in range(xs):
                if all(nmod(x, m) == nmod(y, m) for m in (a, b, c)):
                    ensure(nmod(x, a * b * c) == nmod(y, a * b * c), a, b, c, x, y)
                    n_cases += 1
    return n_cases


@theorem("crt3_exists", "§10 Theorem 3")
def check_crt3_exists(top: int = 7) -> int:
    """``crt3_exists``: for pairwise coprime ``a, b, c`` any three remainders
    are reached.

    Checked for pairwise coprime ``a, b, c < top`` and ``r, s, t < top``.

    >>> 58 % 3, 58 % 4, 58 % 5
    (1, 2, 3)
    """
    n_cases = 0
    for a, b, c in cartesian(range(top), repeat=3):
        if not pairwise_coprime([a, b, c]):
            continue
        bound = max(a, 1) * max(b, 1) * max(c, 1) + 3 * top
        for r, s, t in cartesian(range(top), repeat=3):
            ensure(any(nmod(x, a) == nmod(r, a) and nmod(x, b) == nmod(s, b)
                       and nmod(x, c) == nmod(t, c) for x in range(bound)),
                   a, b, c, r, s, t)
            n_cases += 1
    return n_cases


# ---------------------------------------------------------------- computing k


@theorem("xgcd_spec", "computing k")
def check_xgcd_spec(bound: int = 120) -> int:
    """``xgcd_spec m n``: ``(xgcd m n).1 · m + (xgcd m n).2 · n = gcd(m, n)``.

    Checked for all ``m, n < bound``.

    >>> x, y = xgcd(3, 4); x * 3 + y * 4
    1
    """
    for m in range(bound):
        for n in range(bound):
            x, y = xgcd(m, n)
            ensure(x * m + y * n == gcd(m, n), m, n)
    return bound * bound


def _coprime_pos_pairs(bound):
    return [(a, b) for a in range(1, bound) for b in range(1, bound)
            if coprime(a, b)]


@theorem("crt_cast", "computing k")
def check_crt_cast(bound: int = 16) -> int:
    """``crt_cast``: for ``a, b > 0``, ``crt a b r s`` (as an integer) is
    ``(y b r + x a s) mod a b`` with ``(x, y) = xgcd a b``.

    Checked for all ``1 ≤ a, b < bound`` and ``r, s < bound``.

    >>> x, y = xgcd(2, 5); (y * 5 * 1 + x * 2 * 2) % 10
    7
    """
    n_cases = 0
    for a in range(1, bound):
        for b in range(1, bound):
            x, y = xgcd(a, b)
            for r in range(bound):
                for s in range(bound):
                    ensure(crt(a, b, r, s) == emod(y * b * r + x * a * s, a * b),
                           a, b, r, s)
                    n_cases += 1
    return n_cases


@theorem("crt_mod_left", "computing k")
def check_crt_mod_left(bound: int = 20) -> int:
    """``crt_mod_left``: for coprime ``a, b > 0``, ``crt a b r s % a = r % a``.

    >>> crt(3, 4, 2, 3) % 3
    2
    """
    n_cases = 0
    for a, b in _coprime_pos_pairs(bound):
        for r in range(bound):
            for s in range(0, bound, 3):
                ensure(crt(a, b, r, s) % a == r % a, a, b, r, s)
                n_cases += 1
    return n_cases


@theorem("crt_mod_right", "computing k")
def check_crt_mod_right(bound: int = 20) -> int:
    """``crt_mod_right``: for coprime ``a, b > 0``, ``crt a b r s % b = s % b``.

    >>> crt(3, 4, 2, 3) % 4
    3
    """
    n_cases = 0
    for a, b in _coprime_pos_pairs(bound):
        for r in range(0, bound, 3):
            for s in range(bound):
                ensure(crt(a, b, r, s) % b == s % b, a, b, r, s)
                n_cases += 1
    return n_cases


@theorem("crt_lt", "computing k")
def check_crt_lt(bound: int = 20) -> int:
    """``crt_lt``: for ``a, b > 0`` (coprime or not), ``crt a b r s < a b``.

    >>> crt(4, 6, 1, 2) < 24
    True
    """
    n_cases = 0
    for a in range(1, bound):
        for b in range(1, bound):
            for r in range(0, bound, 2):
                for s in range(0, bound, 2):
                    ensure(crt(a, b, r, s) < a * b, a, b, r, s)
                    n_cases += 1
    return n_cases


@theorem("crt_eq_of_mod", "computing k")
def check_crt_eq_of_mod(bound: int = 14) -> int:
    """``crt_eq_of_mod``: for coprime ``a, b > 0``, any ``y < a b`` with
    ``y ≡ r (mod a)`` and ``y ≡ s (mod b)`` equals ``crt a b r s``.

    >>> crt(2, 5, 1, 2)
    7
    """
    n_cases = 0
    for a, b in _coprime_pos_pairs(bound):
        for r in range(bound):
            for s in range(bound):
                for y in range(a * b):
                    if y % a == r % a and y % b == s % b:
                        ensure(y == crt(a, b, r, s), a, b, r, s, y)
                        n_cases += 1
    return n_cases


@theorem("prod_pos", "computing k")
def check_prod_pos(top: int = 8) -> int:
    """``prod_pos``: a product of positive numbers is positive.

    >>> prod([1, 2, 7])
    14
    """
    n_cases = 0
    for ms in moduli_lists(top, 4, positive=True):
        ensure(prod(ms) > 0, ms)
        n_cases += 1
    return n_cases


@theorem("crtList_mod", "computing k")
def check_crtList_mod(top: int = 9) -> int:
    """``crtList_mod``: for pairwise coprime positive ``ms`` and ``rs`` of the
    same length, ``crtList ms rs % ms[i] = rs[i] % ms[i]`` for every ``i``.

    Checked for pairwise coprime positive lists of up to 3 entries below
    ``top`` and all ``rs`` with entries ``< top``.

    >>> [crtList([2, 3, 5], [1, 2, 2]) % m for m in (2, 3, 5)]
    [1, 2, 2]
    """
    n_cases = 0
    for ms in moduli_lists(top, 3, positive=True):
        if not pairwise_coprime(ms):
            continue
        for rs in cartesian(range(top), repeat=len(ms)):
            x = crtList(ms, list(rs))
            for m, r in zip(ms, rs):
                ensure(x % m == r % m, ms, rs)
            n_cases += 1
    return n_cases


@theorem("crtList_lt", "computing k")
def check_crtList_lt(top: int = 8, trials: int = 3000) -> int:
    """``crtList_lt``: for positive moduli (coprime or not) and any ``rs``,
    ``crtList ms rs < prod ms``.

    Checked on ``trials`` random lists of up to 4 moduli and remainders.

    >>> crtList([4, 6], [1, 2]) < 24
    True
    """
    rng = random.Random(1)
    for _ in range(trials):
        ms = [rng.randrange(1, top) for _ in range(rng.randrange(5))]
        rs = [rng.randrange(3 * top) for _ in range(rng.randrange(5))]
        ensure(crtList(ms, rs) < prod(ms), ms, rs)
    return trials


@theorem("crt_examples", "computing k")
def check_crt_examples() -> int:
    """``crt_examples``: the paper's worked values of ``crt`` and ``crtList``.

    >>> crt(2, 5, 1, 2), crt(3, 4, 0, 2), crt(3, 4, 2, 0)
    (7, 6, 8)
    """
    ensure(crt(2, 5, 1, 2) == 7)
    ensure(crt(3, 4, 0, 2) == 6 and crt(3, 4, 2, 0) == 8)
    ensure(crtList([2, 3, 5], [0, 0, 3]) == 18)
    ensure(crtList([3, 4, 5], [1, 2, 3]) == 58)
    return 5


@theorem("crt_grid", "computing k")
def check_crt_grid() -> int:
    """``crt_grid``: ``crt 2 5`` fills the 2 × 5 grid of Table 1.

    >>> [crt(2, 5, 1, c) for c in range(5)]
    [5, 1, 7, 3, 9]
    """
    ensure([crt(2, 5, 0, c) for c in range(5)] == [0, 6, 2, 8, 4])
    ensure([crt(2, 5, 1, c) for c in range(5)] == [5, 1, 7, 3, 9])
    return 2


# ---------------------------------------------------------------- ring iso


@theorem("pair_add", "ring isomorphism ℤ/ab ≅ ℤ/a × ℤ/b")
def check_pair_add(bound: int = 9) -> int:
    """``pair_add``: ``pair a b ((x + y) % (a b)) = addP a b (pair x) (pair y)``,
    for all ``a, b`` (0 included).

    >>> pair(2, 5, (7 + 8) % 10), addP(2, 5, pair(2, 5, 7), pair(2, 5, 8))
    ((1, 0), (1, 0))
    """
    n_cases = 0
    for a in range(bound):
        for b in range(bound):
            for x in range(2 * bound):
                for y in range(2 * bound):
                    ensure(pair(a, b, nmod(x + y, a * b))
                           == addP(a, b, pair(a, b, x), pair(a, b, y)), a, b, x, y)
                    n_cases += 1
    return n_cases


@theorem("pair_mul", "ring isomorphism ℤ/ab ≅ ℤ/a × ℤ/b")
def check_pair_mul(bound: int = 9) -> int:
    """``pair_mul``: ``pair a b ((x y) % (a b)) = mulP a b (pair x) (pair y)``,
    for all ``a, b`` (0 included).

    >>> pair(2, 5, 7 * 8 % 10), mulP(2, 5, (1, 2), (0, 3))
    ((0, 1), (0, 1))
    """
    n_cases = 0
    for a in range(bound):
        for b in range(bound):
            for x in range(2 * bound):
                for y in range(2 * bound):
                    ensure(pair(a, b, nmod(x * y, a * b))
                           == mulP(a, b, pair(a, b, x), pair(a, b, y)), a, b, x, y)
                    n_cases += 1
    return n_cases


@theorem("pair_one", "ring isomorphism ℤ/ab ≅ ℤ/a × ℤ/b")
def check_pair_one(bound: int = 30) -> int:
    """``pair_one``: ``pair a b (1 % (a b)) = (1 % a, 1 % b)``.

    >>> pair(2, 5, 1 % 10)
    (1, 1)
    """
    for a in range(bound):
        for b in range(bound):
            ensure(pair(a, b, nmod(1, a * b)) == (nmod(1, a), nmod(1, b)), a, b)
    return bound * bound


@theorem("pair_zero", "ring isomorphism ℤ/ab ≅ ℤ/a × ℤ/b")
def check_pair_zero(bound: int = 30) -> int:
    """``pair_zero``: ``pair a b 0 = (0, 0)``.

    >>> pair(3, 4, 0)
    (0, 0)
    """
    for a in range(bound):
        for b in range(bound):
            ensure(pair(a, b, 0) == (0, 0), a, b)
    return bound * bound


@theorem("crt_pair", "ring isomorphism ℤ/ab ≅ ℤ/a × ℤ/b")
def check_crt_pair(bound: int = 16) -> int:
    """``crt_pair``: for coprime ``a, b > 0`` and ``x < a b``,
    ``crt a b (x % a) (x % b) = x``.

    >>> crt(3, 4, 11 % 3, 11 % 4)
    11
    """
    n_cases = 0
    for a, b in _coprime_pos_pairs(bound):
        for x in range(a * b):
            p = pair(a, b, x)
            ensure(crt(a, b, p[0], p[1]) == x, a, b, x)
            n_cases += 1
    return n_cases


@theorem("pair_crt", "ring isomorphism ℤ/ab ≅ ℤ/a × ℤ/b")
def check_pair_crt(bound: int = 16) -> int:
    """``pair_crt``: for coprime ``a, b > 0``, ``r < a``, ``s < b``,
    ``pair a b (crt a b r s) = (r, s)``.

    >>> pair(3, 4, crt(3, 4, 2, 3))
    (2, 3)
    """
    n_cases = 0
    for a, b in _coprime_pos_pairs(bound):
        for r in range(a):
            for s in range(b):
                ensure(pair(a, b, crt(a, b, r, s)) == (r, s), a, b, r, s)
                n_cases += 1
    return n_cases


@theorem("crt_add", "ring isomorphism ℤ/ab ≅ ℤ/a × ℤ/b")
def check_crt_add(bound: int = 8, trials: int = 4000) -> int:
    """``crt_add``: for coprime ``a, b > 0``,
    ``crt a b ((r+r') % a) ((s+s') % b) = (crt a b r s + crt a b r' s') % (a b)``.

    Checked on ``trials`` random choices with ``a, b < bound`` and remainders
    up to ``3 bound``.

    >>> crt(2, 5, (1 + 0) % 2, (2 + 3) % 5), (crt(2, 5, 1, 2) + crt(2, 5, 0, 3)) % 10
    (5, 5)
    """
    rng = random.Random(2)
    pairs = _coprime_pos_pairs(bound)
    for _ in range(trials):
        a, b = rng.choice(pairs)
        r, s, r2, s2 = (rng.randrange(3 * bound) for _ in range(4))
        ensure(crt(a, b, (r + r2) % a, (s + s2) % b)
               == (crt(a, b, r, s) + crt(a, b, r2, s2)) % (a * b), a, b, r, s, r2, s2)
    return trials


@theorem("crt_mul", "ring isomorphism ℤ/ab ≅ ℤ/a × ℤ/b")
def check_crt_mul(bound: int = 8, trials: int = 4000) -> int:
    """``crt_mul``: for coprime ``a, b > 0``,
    ``crt a b ((r r') % a) ((s s') % b) = (crt a b r s · crt a b r' s') % (a b)``.

    >>> crt(2, 5, 1 * 0 % 2, 2 * 3 % 5), crt(2, 5, 1, 2) * crt(2, 5, 0, 3) % 10
    (6, 6)
    """
    rng = random.Random(3)
    pairs = _coprime_pos_pairs(bound)
    for _ in range(trials):
        a, b = rng.choice(pairs)
        r, s, r2, s2 = (rng.randrange(3 * bound) for _ in range(4))
        ensure(crt(a, b, (r * r2) % a, (s * s2) % b)
               == (crt(a, b, r, s) * crt(a, b, r2, s2)) % (a * b), a, b, r, s, r2, s2)
    return trials


@theorem("crt_ring_iso", "ring isomorphism ℤ/ab ≅ ℤ/a × ℤ/b")
def check_crt_ring_iso(bound: int = 9) -> int:
    """``crt_ring_iso``: for coprime ``a, b > 0`` the six facts together:
    ``crt ∘ pair = id`` on ``x < a b``, ``pair ∘ crt = id`` on ``r < a, s < b``,
    ``crt < a b``, and ``pair`` respects ``+``, ``·`` and ``1``.

    Checked exhaustively for coprime ``1 ≤ a, b < bound``.

    >>> pair(3, 4, crt(3, 4, 1, 1)), pair(3, 4, 1)
    ((1, 1), (1, 1))
    """
    n_cases = 0
    for a, b in _coprime_pos_pairs(bound):
        n = a * b
        for x in range(n):
            ensure(crt(a, b, *pair(a, b, x)) == x, a, b, x)
            for y in range(n):
                ensure(pair(a, b, (x + y) % n) == addP(a, b, pair(a, b, x), pair(a, b, y)))
                ensure(pair(a, b, (x * y) % n) == mulP(a, b, pair(a, b, x), pair(a, b, y)))
        for r in range(a):
            for s in range(b):
                ensure(pair(a, b, crt(a, b, r, s)) == (r, s))
                ensure(crt(a, b, r, s) < n)
        ensure(pair(a, b, 1 % n) == (1 % a, 1 % b))
        n_cases += 1
    return n_cases


@theorem("ring_iso_example", "ring isomorphism ℤ/ab ≅ ℤ/a × ℤ/b")
def check_ring_iso_example() -> int:
    """``ring_iso_example``: in ℤ/10 ≅ ℤ/2 × ℤ/5, 7 · 8 = 56 ≡ 6 matches
    (1, 2) · (0, 3) = (0, 1).

    >>> pair(2, 5, 7), pair(2, 5, 8), crt(2, 5, 0, 1)
    ((1, 2), (0, 3), 6)
    """
    ensure(pair(2, 5, 7) == (1, 2) and pair(2, 5, 8) == (0, 3))
    ensure(mulP(2, 5, (1, 2), (0, 3)) == (0, 1))
    ensure(crt(2, 5, 0, 1) == 6 and (7 * 8) % 10 == 6)
    return 3


# ---------------------------------------------------------------- Appendix A


@theorem("idem_2_3_5", "Appendix A idempotent checks")
def check_idem_2_3_5() -> int:
    """``idem_2_3_5``: ``idemCheck [2, 3, 5] [15, 10, 6] = true``.

    >>> idemCheck([2, 3, 5], [15, 10, 6])
    True
    """
    ensure(idemCheck([2, 3, 5], [15, 10, 6]))
    return 1


@theorem("idem_3_4_5", "Appendix A idempotent checks")
def check_idem_3_4_5() -> int:
    """``idem_3_4_5``: ``idemCheck [3, 4, 5] [40, 45, 36] = true``.

    >>> [(e % 3, e % 4, e % 5) for e in (40, 45, 36)]
    [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    """
    ensure(idemCheck([3, 4, 5], [40, 45, 36]))
    return 1


@theorem("idem_2_3_7", "Appendix A idempotent checks")
def check_idem_2_3_7() -> int:
    """``idem_2_3_7``: ``idemCheck [2, 3, 7] [21, 28, 36] = true``.

    >>> (21 + 28 + 36) % 42
    1
    """
    ensure(idemCheck([2, 3, 7], [21, 28, 36]))
    return 1


@theorem("idem_4_9_25", "Appendix A idempotent checks")
def check_idem_4_9_25() -> int:
    """``idem_4_9_25``: ``idemCheck [4, 9, 25] [225, 100, 576] = true``.

    >>> (225 + 100 + 576) % 900
    1
    """
    ensure(idemCheck([4, 9, 25], [225, 100, 576]))
    return 1


@theorem("idem_sums", "Appendix A idempotent checks")
def check_idem_sums() -> int:
    """``idem_sums``: the idempotent sums are 31, 121, 85 and 901.

    >>> 15 + 10 + 6, 40 + 45 + 36, 21 + 28 + 36, 225 + 100 + 576
    (31, 121, 85, 901)
    """
    ensure((15 + 10 + 6, 40 + 45 + 36, 21 + 28 + 36, 225 + 100 + 576)
           == (31, 121, 85, 901))
    return 1


@theorem("lcm_criterion_examples", "§12 recovery checks")
def check_lcm_criterion_examples() -> int:
    """``lcm_criterion_examples``: the digits are told apart by (2, 5), (3, 4),
    (2, 3, 5), (3, 4, 5), but not by (2, 3); (2, 4) gives only 4 tuples.

    >>> tupleCount([2, 5]), tupleCount([2, 3]), tupleCount([2, 4])
    (10, 6, 4)
    """
    for ms in ([2, 5], [3, 4], [2, 3, 5], [3, 4, 5]):
        ensure(tupleCount(ms) == 10, ms)
    ensure(tupleCount([2, 3]) != 10 and tupleCount([2, 4]) == 4)
    return 6
