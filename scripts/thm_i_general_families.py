"""Checks for CRT.lean: the CRT for n moduli that are not coprime, units as a
group isomorphism, the n-moduli CRT for families ``m : Fin k → ℕ``, and the
CRT for integer moduli and n integer congruences.

25 theorems. Run them with ``python verify_all.py --module thm_i_general_families``.

A system of congruences is a list ``s = [(m₁, r₁), …]`` meaning
``x ≡ rᵢ (mod mᵢ)``. A family ``m : Fin k → ℕ`` is a sequence of length ``k``.
"""

from __future__ import annotations

import random
from itertools import product as cartesian
from math import gcd, lcm

from crt_defs import (Compatible, Prime, Solves, UnitsMod, UnitsMod_mul,
                      crtList, crtUnitsIso, lcmL, prod, prodFin, v)
from lean_semantics import coprime, dvd, emod, nmod
from registry import ensure, theorem
from thm_b_n_moduli import pairwise_coprime

PRIMES = [p for p in range(2, 40) if Prime(p)]


def systems(max_m: int = 7, max_r: int = 6, positive: bool = True,
            trials: int = 1500, seed: int = 11):
    """Every system of up to 2 congruences, then ``trials`` random systems of
    3 or 4, with moduli ``< max_m`` and remainders ``< max_r``."""
    lo = 1 if positive else 0
    pairs = [(m, r) for m in range(lo, max_m) for r in range(max_r)]
    yield []
    for q in pairs:
        yield [q]
    for q in pairs:
        for q2 in pairs:
            yield [q, q2]
    rng = random.Random(seed)
    for _ in range(trials):
        yield [rng.choice(pairs) for _ in range(rng.randrange(3, 5))]


def solutions_below(s, limit):
    return [x for x in range(limit) if Solves(x, s)]


# ---------------------------------------------------------------- prime powers


@theorem("split_pow_v", "CRT for n non-coprime moduli")
def check_split_pow_v(bound: int = 600) -> int:
    """``split_pow_v``: for a prime ``p`` and ``a > 0``, ``a = p^(v p a) · a'``
    with ``p ∤ a'``.

    >>> 360 // 2 ** v(2, 360), (360 // 2 ** v(2, 360)) % 2
    (45, 1)
    """
    n_cases = 0
    for p in PRIMES[:8]:
        for a in range(1, bound):
            a2 = a // p ** v(p, a)
            ensure(a == p ** v(p, a) * a2 and not dvd(p, a2), p, a)
            n_cases += 1
    return n_cases


@theorem("prime_pow_dvd_lcm", "CRT for n non-coprime moduli")
def check_prime_pow_dvd_lcm(bound: int = 40) -> int:
    """``prime_pow_dvd_lcm``: for a prime ``p`` and ``a, b > 0``, if ``pᵉ``
    divides ``lcm(a, b)`` it divides ``a`` or ``b``.

    >>> from math import lcm; lcm(12, 18) % 9, 18 % 9
    (0, 0)
    """
    n_cases = 0
    for p in PRIMES[:5]:
        for a in range(1, bound):
            for b in range(1, bound):
                L = lcm(a, b)
                for e in range(7):
                    if dvd(p ** e, L):
                        ensure(dvd(p ** e, a) or dvd(p ** e, b), p, e, a, b)
                        n_cases += 1
    return n_cases


@theorem("dvd_of_prime_pow_dvd", "CRT for n non-coprime moduli")
def check_dvd_of_prime_pow_dvd(bound: int = 120) -> int:
    """``dvd_of_prime_pow_dvd``: if every prime power dividing ``d > 0`` also
    divides ``N``, then ``d ∣ N``.

    >>> 12 % 4, 12 % 3, 12 % 12
    (0, 0, 0)
    """
    n_cases = 0
    for d in range(1, bound):
        pps = [p ** e for p in range(2, d + 1) if Prime(p)
               for e in range(1, 8) if dvd(p ** e, d)]
        for N in range(0, 3 * bound):
            if all(dvd(q, N) for q in pps):
                ensure(dvd(d, N), d, N)
                n_cases += 1
    return n_cases


@theorem("nat_mod_eq_iff_dvd", "CRT for n non-coprime moduli")
def check_nat_mod_eq_iff_dvd(bound: int = 40) -> int:
    """``nat_mod_eq_iff_dvd``: ``r % g = x % g ↔ g ∣ |x - r|`` (any ``g``).

    >>> 17 % 5 == 2 % 5, abs(2 - 17) % 5
    (True, 0)
    """
    n_cases = 0
    for g_ in range(bound):
        for r in range(bound):
            for x in range(bound):
                ensure((nmod(r, g_) == nmod(x, g_)) == dvd(g_, abs(x - r)), g_, r, x)
                n_cases += 1
    return n_cases


# ---------------------------------------------------------------- systems


@theorem("lcmL_pos", "CRT for n non-coprime moduli")
def check_lcmL_pos() -> int:
    """``lcmL_pos``: with positive moduli, ``lcmL s > 0``.

    >>> lcmL([(4, 1), (6, 3), (10, 5)])
    60
    """
    n_cases = 0
    for s in systems():
        ensure(lcmL(s) > 0, s)
        n_cases += 1
    return n_cases


@theorem("dvd_lcmL", "CRT for n non-coprime moduli")
def check_dvd_lcmL() -> int:
    """``dvd_lcmL``: every modulus of ``s`` divides ``lcmL s`` (0 included).

    >>> [60 % m for m in (4, 6, 10)]
    [0, 0, 0]
    """
    n_cases = 0
    for s in systems(positive=False):
        L = lcmL(s)
        for m, _ in s:
            ensure(dvd(m, L), s, m)
            n_cases += 1
    return n_cases


@theorem("prime_pow_dvd_lcmL", "CRT for n non-coprime moduli")
def check_prime_pow_dvd_lcmL() -> int:
    """``prime_pow_dvd_lcmL``: for a prime ``p``, ``e > 0`` and positive moduli,
    if ``pᵉ ∣ lcmL s`` then ``pᵉ`` divides one of the moduli.

    >>> 60 % 4, 4 % 4
    (0, 0)
    """
    n_cases = 0
    for s in systems():
        L = lcmL(s)
        for p in PRIMES[:4]:
            for e in range(1, 5):
                if dvd(p ** e, L):
                    ensure(any(dvd(p ** e, m) for m, _ in s), s, p, e)
                    n_cases += 1
    return n_cases


@theorem("crtL_necessary", "CRT for n non-coprime moduli")
def check_crtL_necessary() -> int:
    """``crtL_necessary``: a system with a solution is compatible (any moduli).

    >>> Solves(45, [(4, 1), (6, 3)]), Compatible([(4, 1), (6, 3)])
    (True, True)
    """
    n_cases = 0
    for s in systems(positive=False, trials=600):
        for x in range(40):
            if Solves(x, s):
                ensure(Compatible(s), s, x)
                n_cases += 1
    return n_cases


@theorem("crtL_unique", "CRT for n non-coprime moduli")
def check_crtL_unique() -> int:
    """``crtL_unique``: two solutions of a system agree mod ``lcmL s``
    (any moduli).

    >>> [x for x in range(130) if Solves(x, [(4, 1), (6, 3), (10, 5)])]
    [45, 105]
    """
    n_cases = 0
    for s in systems(positive=False, trials=600):
        L = lcmL(s)
        sols = [x for x in range(60) if Solves(x, s)]
        ensure(len({nmod(x, L) for x in sols}) <= 1, s)
        n_cases += 1
    return n_cases


@theorem("crtL_sufficient", "CRT for n non-coprime moduli")
def check_crtL_sufficient() -> int:
    """``crtL_sufficient``: a compatible system with positive moduli has a
    solution.

    >>> Compatible([(4, 1), (6, 3), (10, 5)]), Solves(45, [(4, 1), (6, 3), (10, 5)])
    (True, True)
    """
    n_cases = 0
    for s in systems():
        if Compatible(s):
            ensure(solutions_below(s, lcmL(s)), s)
            n_cases += 1
    return n_cases


@theorem("crt_general_list", "CRT for n non-coprime moduli")
def check_crt_general_list() -> int:
    """``crt_general_list``: for positive moduli, a system is solvable iff it
    is compatible, and solutions agree mod ``lcmL s``.

    Solvability is decided by searching ``x < lcmL s`` (enough, since each
    ``x % mᵢ`` depends only on ``x mod lcmL s``).

    >>> Compatible([(4, 1), (6, 3), (9, 1)])
    False
    """
    n_cases = 0
    for s in systems():
        L = lcmL(s)
        sols = solutions_below(s, 2 * L)
        ensure(bool(sols) == Compatible(s), s)
        ensure(len({x % L for x in sols}) <= 1, s)
        n_cases += 1
    return n_cases


@theorem("crt_general_list_examples", "CRT for n non-coprime moduli")
def check_crt_general_list_examples() -> int:
    """``crt_general_list_examples``: 45 solves ``x ≡ 1, 3, 5 (mod 4, 6, 10)``,
    whose lcm is 60; ``x ≡ 1, 3, 1 (mod 4, 6, 9)`` has no solution.

    >>> solutions_below([(4, 1), (6, 3), (9, 1)], 36)
    []
    """
    ensure(Solves(45, [(4, 1), (6, 3), (10, 5)]))
    ensure(lcmL([(4, 1), (6, 3), (10, 5)]) == 60)
    ensure(not solutions_below([(4, 1), (6, 3), (9, 1)], lcmL([(4, 1), (6, 3), (9, 1)])))
    return 3


# ---------------------------------------------------------------- units group


@theorem("UnitsMod.inv_exists", "units as a group isomorphism")
def check_UnitsMod_inv_exists(bound: int = 120) -> int:
    """``UnitsMod.inv_exists``: every unit of ℤ/n has an inverse among the units.

    >>> [next(y for y in UnitsMod(10) if UnitsMod_mul(10, x, y) == 1) for x in UnitsMod(10)]
    [1, 7, 3, 9]
    """
    n_cases = 0
    for n in range(bound):
        U = UnitsMod(n)
        for x in U:
            ensure(any(UnitsMod_mul(n, x, y) == nmod(1, n) for y in U), n, x)
            n_cases += 1
    return n_cases


@theorem("FinUnitsIso.bijective", "units as a group isomorphism")
def check_FinUnitsIso_bijective(bound: int = 13) -> int:
    """``FinUnitsIso.bijective``: the map of a ``FinUnitsIso`` is a bijection.

    Checked on ``crtUnitsIso a b`` for coprime ``1 ≤ a, b < bound``, together
    with all laws of the structure on every unit.

    >>> sorted(crtUnitsIso(2, 5).toFun(x) for x in UnitsMod(10))
    [(1, 1), (1, 2), (1, 3), (1, 4)]
    """
    n_cases = 0
    for a in range(1, bound):
        for b in range(1, bound):
            if not coprime(a, b):
                continue
            iso = crtUnitsIso(a, b)
            ensure(iso.laws(), a, b)
            images = [iso.toFun(x) for x in UnitsMod(a * b)]
            ensure(len(set(images)) == len(images), a, b)
            ensure(set(images) == set(cartesian(UnitsMod(a), UnitsMod(b))), a, b)
            n_cases += 1
    return n_cases


@theorem("crtUnitsIso_example", "units as a group isomorphism")
def check_crtUnitsIso_example() -> int:
    """``crtUnitsIso_example``: in (ℤ/10)× ≅ (ℤ/2)× × (ℤ/5)×, 3 ↦ (1, 3),
    7 ↦ (1, 2), and 3 · 7 = 21 ≡ 1 ↦ (1, 1).

    >>> iso = crtUnitsIso(2, 5); iso.toFun(3), iso.toFun(7), iso.toFun(UnitsMod_mul(10, 3, 7))
    ((1, 3), (1, 2), (1, 1))
    """
    iso = crtUnitsIso(2, 5)
    ensure(iso.toFun(3) == (1, 3) and iso.toFun(7)[1] == 2)
    ensure(UnitsMod_mul(10, 3, 7) == 1 and iso.toFun(UnitsMod_mul(10, 3, 7))[1] == 1)
    return 3


# ---------------------------------------------------------------- families


def families(top: int = 8, max_k: int = 3, positive: bool = True):
    lo = 1 if positive else 0
    for k in range(max_k + 1):
        yield from cartesian(range(lo, top), repeat=k)


def _fam_coprime(m) -> bool:
    return all(coprime(m[i], m[j]) for i in range(len(m)) for j in range(len(m)) if i != j)


@theorem("pairwise_ofFn", "n-moduli CRT for families")
def check_pairwise_ofFn() -> int:
    """``pairwise_ofFn``: if ``m i`` and ``m j`` are coprime for all ``i ≠ j``,
    the list ``[m 0, …, m (k-1)]`` is pairwise coprime.

    >>> pairwise_coprime([2, 3, 5])
    True
    """
    n_cases = 0
    for m in families(positive=False):
        if _fam_coprime(m):
            ensure(pairwise_coprime(list(m)), m)
            n_cases += 1
    return n_cases


@theorem("pos_ofFn", "n-moduli CRT for families")
def check_pos_ofFn() -> int:
    """``pos_ofFn``: if every ``m i > 0``, every entry of the list is ``> 0``.

    >>> all(n > 0 for n in [2, 3, 5])
    True
    """
    n_cases = 0
    for m in families():
        ensure(all(n > 0 for n in list(m)), m)
        n_cases += 1
    return n_cases


@theorem("crtFin", "n-moduli CRT for families")
def check_crtFin(top: int = 9) -> int:
    """``crtFin`` (**Theorem 4 for families**): for pairwise coprime positive
    ``m : Fin k → ℕ`` and any ``r``, ``x = crtList m r`` is below ``∏ m i`` with
    ``x % m i = r i % m i``; and numbers agreeing mod every ``m i`` agree mod
    ``∏ m i``.

    >>> x = crtList([2, 3, 5], [1, 2, 2]); x, [x % m for m in (2, 3, 5)]
    (17, [1, 2, 2])
    """
    n_cases = 0
    for m in families(top):
        if not _fam_coprime(m):
            continue
        P = prodFin(m)
        for r in cartesian(range(top), repeat=len(m)):
            x = crtList(list(m), list(r))
            ensure(x < P and all(x % mi == ri % mi for mi, ri in zip(m, r)), m, r)
            n_cases += 1
        for x in range(0, 2 * P, max(1, P // 7)):
            for y in range(2 * P):
                if all(x % mi == y % mi for mi in m):
                    ensure(x % P == y % P, m, x, y)
    return n_cases


@theorem("crt_general_fin", "n-moduli CRT for families")
def check_crt_general_fin(top: int = 7) -> int:
    """``crt_general_fin``: for positive ``m : Fin k → ℕ`` and any ``r``, the
    congruences ``x ≡ r i (mod m i)`` are solvable iff
    ``r i ≡ r j (mod gcd(m i, m j))`` for all ``i, j``; solutions agree mod
    the lcm.

    >>> [x for x in range(60) if x % 4 == 1 and x % 6 == 3 and x % 10 == 5]
    [45]
    """
    n_cases = 0
    for m in families(top, 2):
        for r in cartesian(range(top), repeat=len(m)):
            s = list(zip(m, r))
            L = lcmL(s)
            sols = solutions_below(s, 2 * L)
            compat = all(r[i] % gcd(m[i], m[j]) == r[j] % gcd(m[i], m[j])
                         for i in range(len(m)) for j in range(len(m)))
            ensure(bool(sols) == compat, m, r)
            ensure(len({x % L for x in sols}) <= 1, m, r)
            n_cases += 1
    return n_cases


@theorem("crtFin_example", "n-moduli CRT for families")
def check_crtFin_example() -> int:
    """``crtFin_example``: for ``m = (2, 3, 5)``, ``r = (1, 2, 2)`` the solution
    is 17, and ``∏ m i = 30``.

    >>> crtList([2, 3, 5], [1, 2, 2]), prodFin([2, 3, 5])
    (17, 30)
    """
    ensure(crtList([2, 3, 5], [1, 2, 2]) == 17 and prodFin([2, 3, 5]) == 30)
    return 2


# ---------------------------------------------------------------- integer moduli


@theorem("emod_natAbs", "integer moduli")
def check_emod_natAbs() -> int:
    """``emod_natAbs``: ``x % |a| = x % a`` for all integers ``x, a``
    (a negative modulus acts like its absolute value).

    >>> emod(17, 3), emod(17, -3), emod(-17, -3)
    (2, 2, 1)
    """
    n_cases = 0
    for a in range(-25, 26):
        for x in range(-60, 61):
            ensure(emod(x, abs(a)) == emod(x, a), x, a)
            n_cases += 1
    return n_cases


@theorem("crt_int_moduli", "integer moduli")
def check_crt_int_moduli(bound: int = 9) -> int:
    """``crt_int_moduli`` (**Theorem 2 for integer moduli**): for nonzero
    integers ``a, b`` with ``gcd(|a|, |b|) = 1``, any integer remainders are
    reached by some ``x``, and integers agreeing mod ``a`` and ``b`` agree mod
    ``a b``.

    >>> emod(17, -3) == emod(2, -3), emod(17, 5) == emod(2, 5), emod(17, -15) == emod(2, -15)
    (True, True, True)
    """
    n_cases = 0
    mods = [a for a in range(-bound, bound + 1) if a != 0]
    for a in mods:
        for b in mods:
            if not coprime(abs(a), abs(b)):
                continue
            for r in range(-6, 7):
                for s in range(-6, 7):
                    ensure(any(emod(x, a) == emod(r, a) and emod(x, b) == emod(s, b)
                               for x in range(abs(a * b))), a, b, r, s)
                    n_cases += 1
            for x in range(-20, 21):
                for y in range(-20, 21):
                    if emod(x, a) == emod(y, a) and emod(x, b) == emod(y, b):
                        ensure(emod(x, a * b) == emod(y, a * b), a, b, x, y)
                        n_cases += 1
    return n_cases


def _int_systems(top: int = 8):
    for k in range(4):
        for ms in cartesian(range(1, top), repeat=k):
            if pairwise_coprime(list(ms)):
                yield list(ms)


@theorem("crtListInt_exists", "integer moduli")
def check_crtListInt_exists(top: int = 8, trials: int = 20) -> int:
    """``crtListInt_exists``: for pairwise coprime positive moduli and any
    integer remainders, some integer ``x`` solves every ``x ≡ rᵢ (mod mᵢ)``.

    Checked for pairwise coprime positive lists of up to 3 moduli below
    ``top``, with ``trials`` random integer remainder lists each.

    >>> emod(17, 2) == emod(-1, 2), emod(17, 3) == emod(2, 3), emod(17, 5) == emod(2, 5)
    (True, True, True)
    """
    rng = random.Random(13)
    n_cases = 0
    for ms in _int_systems(top):
        P = prod(ms)
        for _ in range(trials):
            rs = [rng.randrange(-50, 51) for _ in ms]
            ensure(any(all(emod(x, m) == emod(r, m) for m, r in zip(ms, rs))
                       for x in range(P)), ms, rs)
            n_cases += 1
    return n_cases


@theorem("crtListInt_unique", "integer moduli")
def check_crtListInt_unique(top: int = 7) -> int:
    """``crtListInt_unique``: integers agreeing mod every ``mᵢ`` (pairwise
    coprime, 0 allowed) agree mod ``prod ms``.

    >>> emod(-13, 30) == emod(17, 30)
    True
    """
    n_cases = 0
    for k in range(4):
        for ms in cartesian(range(0, top), repeat=k):
            ms = list(ms)
            if not pairwise_coprime(ms):
                continue
            P = prod(ms)
            for x in range(-30, 31, 3):
                for y in range(-30, 31):
                    if all(emod(x, m) == emod(y, m) for m in ms):
                        ensure(emod(x, P) == emod(y, P), ms, x, y)
                        n_cases += 1
    return n_cases


@theorem("crt_int_moduli_example", "integer moduli")
def check_crt_int_moduli_example() -> int:
    """``crt_int_moduli_example``: 17 and 2 agree mod -3 and mod 5, hence mod
    -15; and 17 solves ``x ≡ -1, 2 (mod 2, 3)``.

    >>> emod(17, -15), emod(2, -15), emod(17, 2), emod(-1, 2)
    (2, 2, 1, 1)
    """
    ensure(emod(17, -3) == emod(2, -3) and emod(17, 5) == emod(2, 5))
    ensure(emod(17, -15) == emod(2, -15))
    ensure(emod(17, 2) == emod(-1, 2) and emod(17, 3) == emod(2, 3))
    return 3
