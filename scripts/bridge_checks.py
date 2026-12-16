"""Checks for ``bridge/MathlibBridge.lean``: CRT.lean's definitions are Mathlib's.

The bridge proves, with Mathlib v4.36.0, that each definition of ``CRT.lean``
is the Mathlib notion of the same name (``Prime`` is ``Nat.Prime``, ``v`` is
``padicValNat``, ``crt`` is ``Nat.chineseRemainder``, ``g(2k+1)`` is the double
factorial, …), and restates Theorems 2, 4, 5, 6 and 9 in Mathlib's terms.

Each check below compares the ``crt_defs`` port of the CRT.lean definition with
an independent computation of the Mathlib notion in ``mathlib_terms``, on many
values. They are registered as ``Bridge.<name>``, after the bridge's namespace
``CRTPairing.Bridge``.

41 theorems. Run them with ``python verify_all.py --module bridge_checks``.
"""

from __future__ import annotations

import random
from itertools import product as iproduct
from math import gcd, lcm, prod as mprod

from crt_defs import (Compatible, OddPrime, Prime, R, Solves, crt, crtIso, crtList,
                      crtPiIso, crtUnitsIso, e, g, lcmL, oddLcm, oddPrimeCount, oddProd,
                      primeCountR, prod, prodTo, sumTo, totient, v, waitingCount)
from lean_semantics import coprime, emod, ndiv, tsub
from mathlib_terms import (chinese_remainder, chinese_remainder_of_list,
                           chinese_remainder_prime, double_factorial, finset_lcm,
                           mod_eq, multiplicity, nat_prime, nat_totient, odd_primes_upto,
                           odd_range, padic_val_nat, prime_factors_list, prod_filter_odd,
                           ratio, zmod_chinese_remainder, zmod_is_unit,
                           zmod_prod_equiv_pi)
from registry import ensure, theorem

SEC_DEFS = "Mathlib bridge: definitions"
SEC_CRT = "Mathlib bridge: the CRT"
SEC_13 = "Mathlib bridge: Section 13"
SEC_GAP = "Mathlib bridge: the gap"


def _rng(seed: int) -> random.Random:
    return random.Random(seed)


def _coprime_lists(n_lists: int, seed: int, max_len: int = 4, top: int = 12):
    """Random pairwise coprime lists of positive moduli."""
    rng = _rng(seed)
    out = []
    while len(out) < n_lists:
        ms = [rng.randint(1, top) for _ in range(rng.randint(1, max_len))]
        if all(gcd(a, b) == 1 for i, a in enumerate(ms) for b in ms[i + 1:]):
            out.append(ms)
    return out


# ---------------------------------------------------------------------------
# Primes and exponents
# ---------------------------------------------------------------------------


@theorem("Bridge.prime_iff", SEC_DEFS)
def check_prime_iff(bound: int = 3000) -> int:
    """``prime_iff``: ``Prime p ↔ Nat.Prime p``.

    >>> [p for p in range(12) if Prime(p)] == [p for p in range(12) if nat_prime(p)]
    True
    """
    for p in range(bound):
        ensure(Prime(p) == nat_prime(p), p)
    return bound


@theorem("Bridge.v_eq_multiplicity", SEC_DEFS)
def check_v_eq_multiplicity(bound: int = 600) -> int:
    """``v_eq_multiplicity``: for a prime ``p`` and ``m > 0``,
    ``v p m = multiplicity p m``.

    >>> v(2, 48), multiplicity(2, 48)
    (4, 4)
    """
    count = 0
    for p in range(2, 40):
        if nat_prime(p):
            for m in range(1, bound):
                ensure(v(p, m) == multiplicity(p, m), p, m)
                count += 1
    return count


@theorem("Bridge.v_eq_padicValNat", SEC_DEFS)
def check_v_eq_padicValNat(bound: int = 600) -> int:
    """``v_eq_padicValNat``: for a prime ``p`` and ``m > 0``,
    ``v p m = padicValNat p m``.

    >>> v(3, 54), padic_val_nat(3, 54)
    (3, 3)
    """
    count = 0
    for p in range(2, 40):
        if nat_prime(p):
            for m in range(1, bound):
                ensure(v(p, m) == padic_val_nat(p, m), p, m)
                count += 1
    return count


# ---------------------------------------------------------------------------
# Products, factorisation and the totient
# ---------------------------------------------------------------------------


@theorem("Bridge.prod_eq", SEC_DEFS)
def check_prod_eq(n_cases: int = 3000) -> int:
    """``prod_eq``: ``prod ps = ps.prod`` (``List.prod``).

    >>> prod([2, 3, 7]), prod([])
    (42, 1)
    """
    rng = _rng(1)
    for _ in range(n_cases):
        ps = [rng.randint(0, 30) for _ in range(rng.randint(0, 6))]
        ensure(prod(ps) == mprod(ps), ps)
    return n_cases


@theorem("Bridge.perm_primeFactorsList", SEC_DEFS)
def check_perm_primeFactorsList(n_cases: int = 2000) -> int:
    """``perm_primeFactorsList``: a list of primes with product ``n`` is a
    rearrangement of ``Nat.primeFactorsList n``.

    >>> sorted([5, 2, 3, 2]) == prime_factors_list(prod([5, 2, 3, 2]))
    True
    """
    rng = _rng(2)
    primes = [p for p in range(60) if nat_prime(p)]
    for _ in range(n_cases):
        ps = [rng.choice(primes) for _ in range(rng.randint(0, 6))]
        ensure(sorted(ps) == prime_factors_list(prod(ps)), ps)
    return n_cases


@theorem("Bridge.sumTo_ite_eq_card", SEC_DEFS)
def check_sumTo_ite_eq_card(bound: int = 200) -> int:
    """``sumTo_ite_eq_card``: a sum of 0/1 terms counts a filtered range.

    >>> sumTo(lambda k: 1 if k % 3 == 0 else 0, 10), len([k for k in range(10) if k % 3 == 0])
    (4, 4)
    """
    preds = [lambda k: k % 2 == 1, lambda k: k % 3 == 0, nat_prime,
             lambda k: k * k < 50, lambda k: False]
    count = 0
    for P in preds:
        for m in range(bound):
            ensure(sumTo(lambda k: 1 if P(k) else 0, m)
                   == len([k for k in range(m) if P(k)]), m)
            count += 1
    return count


@theorem("Bridge.totient_eq", SEC_DEFS)
def check_totient_eq(bound: int = 600) -> int:
    """``totient_eq``: ``totient n = Nat.totient n``.

    >>> [totient(n) for n in range(8)] == [nat_totient(n) for n in range(8)]
    True
    """
    for n in range(bound):
        ensure(totient(n) == nat_totient(n), n)
    return bound


# ---------------------------------------------------------------------------
# The Chinese remainder theorem
# ---------------------------------------------------------------------------


@theorem("Bridge.crt_eq_chineseRemainder", SEC_CRT)
def check_crt_eq_chineseRemainder(bound: int = 22) -> int:
    """``crt_eq_chineseRemainder``: for coprime positive ``a, b``,
    ``crt a b r s`` is the value of ``Nat.chineseRemainder``.

    >>> crt(3, 5, 2, 3), chinese_remainder(3, 5, 2, 3)
    (8, 8)
    """
    count = 0
    for a in range(1, bound):
        for b in range(1, bound):
            if gcd(a, b) != 1:
                continue
            for r in range(0, a + 3, 2):
                for s in range(0, b + 3, 3):
                    ensure(crt(a, b, r, s) == chinese_remainder(a, b, r, s), a, b, r, s)
                    count += 1
    return count


@theorem("Bridge.crtIso_eq_chineseRemainder", SEC_CRT)
def check_crtIso_eq_chineseRemainder(bound: int = 16) -> int:
    """``crtIso_eq_chineseRemainder``: ``crtIso`` agrees with Mathlib's ring
    isomorphism ``ZMod.chineseRemainder``.

    >>> crtIso(3, 5).toFun(7), zmod_chinese_remainder(3, 5, 7)
    ((1, 2), (1, 2))
    """
    count = 0
    for a in range(1, bound):
        for b in range(1, bound):
            if gcd(a, b) != 1:
                continue
            iso = crtIso(a, b)
            for x in range(a * b):
                ensure(tuple(iso.toFun(x)) == zmod_chinese_remainder(a, b, x), a, b, x)
                count += 1
    return count


# ---------------------------------------------------------------------------
# Section 13 in Mathlib terms
# ---------------------------------------------------------------------------


@theorem("Bridge.oddProd_eq_doubleFactorial", SEC_13)
def check_oddProd_eq_doubleFactorial(bound: int = 120) -> int:
    """``oddProd_eq_doubleFactorial``: ``oddProd k = (2k + 1)‼``.

    >>> oddProd(4), double_factorial(9)
    (945, 945)
    """
    for k in range(bound):
        ensure(oddProd(k) == double_factorial(2 * k + 1), k)
    return bound


@theorem("Bridge.g_odd_eq_doubleFactorial", SEC_13)
def check_g_odd_eq_doubleFactorial(bound: int = 120) -> int:
    """``g_odd_eq_doubleFactorial``: ``g (2k + 1) = (2k + 1)‼``.

    >>> g(9), double_factorial(9)
    (945, 945)
    """
    for k in range(bound):
        ensure(g(2 * k + 1) == double_factorial(2 * k + 1), k)
    return bound


@theorem("Bridge.sumTo_eq", SEC_13)
def check_sumTo_eq(bound: int = 150) -> int:
    """``sumTo_eq``: ``sumTo f n = ∑ i ∈ range n, f i``.

    >>> sumTo(lambda i: i * i, 4), sum(i * i for i in range(4))
    (14, 14)
    """
    fs = [lambda i: i, lambda i: i * i, lambda i: i % 7, lambda i: 3]
    count = 0
    for f in fs:
        for n in range(bound):
            ensure(sumTo(f, n) == sum(f(i) for i in range(n)), n)
            count += 1
    return count


@theorem("Bridge.prodTo_eq", SEC_13)
def check_prodTo_eq(bound: int = 60) -> int:
    """``prodTo_eq``: ``prodTo f n = ∏ i ∈ range n, f i``.

    >>> prodTo(lambda i: i + 1, 5), mprod(i + 1 for i in range(5))
    (120, 120)
    """
    fs = [lambda i: i + 1, lambda i: 2, lambda i: i % 5 + 1, lambda i: i]
    count = 0
    for f in fs:
        for n in range(bound):
            ensure(prodTo(f, n) == mprod(f(i) for i in range(n)), n)
            count += 1
    return count


@theorem("Bridge.oddPrime_iff", SEC_13)
def check_oddPrime_iff(bound: int = 3000) -> int:
    """``oddPrime_iff``: ``OddPrime p ↔ Nat.Prime p ∧ p % 2 = 1``.

    >>> OddPrime(2), OddPrime(3)
    (False, True)
    """
    for p in range(bound):
        ensure(OddPrime(p) == (nat_prime(p) and p % 2 == 1), p)
    return bound


@theorem("Bridge.oddLcm_eq", SEC_13)
def check_oddLcm_eq(bound: int = 200) -> int:
    """``oddLcm_eq``: ``oddLcm x`` is the ``Finset.lcm`` of the odd numbers ``≤ x``.

    >>> oddLcm(9), finset_lcm(odd_range(9))
    (315, 315)
    """
    for x in range(bound):
        ensure(oddLcm(x) == finset_lcm(odd_range(x)), x)
    return bound


@theorem("Bridge.e_eq", SEC_13)
def check_e_eq(bound: int = 120) -> int:
    """``e_eq``: ``e p x = ∑ i ∈ range x, ((x / p ^ (i + 1) + 1) / 2 - 1)``.

    >>> e(3, 27)
    5
    """
    count = 0
    for p in range(0, 30):
        for x in range(bound):
            ensure(e(p, x) == sum(tsub((ndiv(x, p ** (i + 1)) + 1) // 2, 1)
                                  for i in range(x)), p, x)
            count += 1
    return count


@theorem("Bridge.R_eq", SEC_13)
def check_R_eq(bound: int = 120) -> int:
    """``R_eq``: ``R x = ∏ p ^ e p x`` over the odd primes ``p ≤ x`` (as a
    ``Finset`` product with ``Nat.Prime``).

    >>> R(21)
    945
    """
    for x in range(bound):
        ensure(R(x) == mprod(p ** e(p, x) for p in odd_primes_upto(x)), x)
    return bound


@theorem("Bridge.g_eq_prod_odd", SEC_13)
def check_g_eq_prod_odd(bound: int = 200) -> int:
    """``g_eq_prod_odd``: ``g x = ∏ k ∈ (range (x + 1)).filter Odd, k``.

    >>> g(10), prod_filter_odd(10)
    (945, 945)
    """
    for x in range(bound):
        ensure(g(x) == prod_filter_odd(x), x)
    return bound


@theorem("Bridge.theorem5", SEC_13)
def check_theorem5(bound: int = 120) -> int:
    """``theorem5``: **Theorem 5 in Mathlib terms only**: the product of the odd
    numbers ``≤ x`` is their ``Finset.lcm`` times ``∏ P ^ e_P(x)`` over the odd
    primes ``P ≤ x``.

    >>> prod_filter_odd(15) == finset_lcm(odd_range(15)) * ratio(15)
    True
    """
    for x in range(bound):
        ensure(prod_filter_odd(x) == finset_lcm(odd_range(x)) * ratio(x), x)
    return bound


@theorem("Bridge.R_jump_iff_natPrime", SEC_13)
def check_R_jump_iff_natPrime(bound: int = 200) -> int:
    """``R_jump_iff_natPrime``: ``R (x + 1) ≠ R x ↔`` ``x + 1`` is odd, ``> 1``
    and not ``Nat.Prime``.

    >>> [x + 1 for x in range(30) if R(x + 1) != R(x)]
    [9, 15, 21, 25, 27]
    """
    for x in range(bound):
        m = x + 1
        ensure((R(m) != R(x)) == (m % 2 == 1 and m > 1 and not nat_prime(m)), x)
    return bound


@theorem("Bridge.ratio_eq_R", SEC_13)
def check_ratio_eq_R(bound: int = 120) -> int:
    """``ratio_eq_R``: the bridge's ``ratio x``, written in Mathlib terms only,
    is CRT.lean's ``R x``.

    >>> ratio(27), R(27)
    (42525, 42525)
    """
    for x in range(bound):
        ensure(ratio(x) == R(x), x)
    return bound


@theorem("Bridge.theorem5'", SEC_13)
def check_theorem5_prime(bound: int = 120) -> int:
    """``theorem5'``: ``∏ odd k ≤ x = lcm · ratio x``.

    >>> prod_filter_odd(27) // finset_lcm(odd_range(27)) == ratio(27)
    True
    """
    for x in range(bound):
        ensure(prod_filter_odd(x) == finset_lcm(odd_range(x)) * ratio(x), x)
    return bound


@theorem("Bridge.theorem6", SEC_13)
def check_theorem6(bound: int = 150) -> int:
    """``theorem6``: **Theorem 6 in Mathlib terms**: ``ratio (x + 1) ≠ ratio x``
    exactly when ``x + 1`` is odd, ``> 1`` and not prime.

    >>> [x + 1 for x in range(40) if ratio(x + 1) != ratio(x)]
    [9, 15, 21, 25, 27, 33, 35, 39]
    """
    for x in range(bound):
        m = x + 1
        ensure((ratio(m) != ratio(x)) == (m % 2 == 1 and m > 1 and not nat_prime(m)), x)
    return bound


# ---------------------------------------------------------------------------
# Theorem 4 as one ring isomorphism; units
# ---------------------------------------------------------------------------


@theorem("Bridge.pairwise_coprime_get", SEC_CRT)
def check_pairwise_coprime_get(n_cases: int = 400) -> int:
    """``pairwise_coprime_get``: a pairwise coprime list gives a pairwise
    coprime family ``i ↦ ms[i]``.

    >>> ms = [3, 5, 8]; all(gcd(ms[i], ms[j]) == 1 for i in range(3) for j in range(3) if i != j)
    True
    """
    for ms in _coprime_lists(n_cases, 3):
        n = len(ms)
        ensure(all(gcd(ms[i], ms[j]) == 1 for i in range(n) for j in range(n) if i != j), ms)
    return n_cases


@theorem("Bridge.prod_eq_prod_get", SEC_CRT)
def check_prod_eq_prod_get(n_cases: int = 2000) -> int:
    """``prod_eq_prod_get``: ``prod ms = ∏ i : Fin ms.length, ms[i]``.

    >>> prod([3, 5, 7]), mprod([3, 5, 7][i] for i in range(3))
    (105, 105)
    """
    rng = _rng(4)
    for _ in range(n_cases):
        ms = [rng.randint(0, 20) for _ in range(rng.randint(0, 5))]
        ensure(prod(ms) == mprod(ms[i] for i in range(len(ms))), ms)
    return n_cases


@theorem("Bridge.crtPiIso_eq_prodEquivPi", SEC_CRT)
def check_crtPiIso_eq_prodEquivPi(n_lists: int = 120) -> int:
    """``crtPiIso_eq_prodEquivPi``: ``crtPiIso`` agrees with Mathlib's ring
    isomorphism ``ZMod.prodEquivPi``.

    >>> crtPiIso([3, 5, 7]).toFun(52), zmod_prod_equiv_pi([3, 5, 7], 52)
    ((1, 2, 3), (1, 2, 3))
    """
    count = 0
    for ms in _coprime_lists(n_lists, 5, max_len=3, top=9):
        iso = crtPiIso(ms)
        for x in range(prod(ms)):
            ensure(tuple(iso.toFun(x)) == zmod_prod_equiv_pi(ms, x), ms, x)
            count += 1
    return count


@theorem("Bridge.unitsMod_iff_isUnit", SEC_CRT)
def check_unitsMod_iff_isUnit(bound: int = 40) -> int:
    """``unitsMod_iff_isUnit``: ``Nat.Coprime x n ↔ IsUnit (x : ZMod n)``,
    including ``n = 0`` (``ZMod 0 = ℤ``).

    >>> [x for x in range(10) if coprime(x, 10)] == [x for x in range(10) if zmod_is_unit(x, 10)]
    True
    """
    count = 0
    for n in range(bound):
        for x in range(2 * bound):
            ensure(coprime(x, n) == zmod_is_unit(x, n), x, n)
            count += 1
    return count


@theorem("Bridge.crtUnitsIso_eq_prodUnits", SEC_CRT)
def check_crtUnitsIso_eq_prodUnits(bound: int = 14) -> int:
    """``crtUnitsIso_eq_prodUnits``: ``crtUnitsIso`` agrees with Mathlib's units
    isomorphism ``(ZMod (a b))ˣ ≃* (ZMod a)ˣ × (ZMod b)ˣ``: both send a unit to
    its remainders, which are units again.

    >>> crtUnitsIso(3, 5).toFun(7)
    (1, 2)
    """
    count = 0
    for a in range(1, bound):
        for b in range(1, bound):
            if gcd(a, b) != 1:
                continue
            iso = crtUnitsIso(a, b)
            for u in range(a * b):
                if not zmod_is_unit(u, a * b):
                    continue
                img = tuple(iso.toFun(u))
                ensure(img == zmod_chinese_remainder(a, b, u), a, b, u)
                ensure(zmod_is_unit(img[0], a) and zmod_is_unit(img[1], b), a, b, u)
                count += 1
    return count


# ---------------------------------------------------------------------------
# CRT for n moduli, not necessarily coprime
# ---------------------------------------------------------------------------


def _systems(n_cases: int, seed: int, top: int = 12):
    rng = _rng(seed)
    for _ in range(n_cases):
        k = rng.randint(0, 3)
        yield [(rng.randint(1, top), rng.randint(0, 20)) for _ in range(k)]


@theorem("Bridge.solves_iff", SEC_CRT)
def check_solves_iff(n_cases: int = 1500) -> int:
    """``solves_iff``: ``Solves x s ↔ ∀ (m, r) ∈ s, x ≡ r [MOD m]``.

    >>> Solves(23, [(3, 2), (5, 3), (7, 2)])
    True
    """
    rng = _rng(6)
    count = 0
    for s in _systems(n_cases, 7, top=10):
        s = s + [(0, 5)] if rng.random() < 0.1 else s
        for x in range(0, 40, 3):
            ensure(Solves(x, s) == all(mod_eq(x, r, m) for m, r in s), x, s)
            count += 1
    return count


@theorem("Bridge.compatible_iff", SEC_CRT)
def check_compatible_iff(n_cases: int = 3000) -> int:
    """``compatible_iff``: ``Compatible s ↔`` every two remainders agree
    modulo the gcd of their moduli.

    >>> Compatible([(4, 1), (6, 3)]), Compatible([(4, 1), (6, 2)])
    (True, False)
    """
    for s in _systems(n_cases, 8):
        ensure(Compatible(s) == all(mod_eq(r, r2, gcd(m, m2))
                                    for m, r in s for m2, r2 in s), s)
    return n_cases


@theorem("Bridge.lcmL_eq", SEC_CRT)
def check_lcmL_eq(n_cases: int = 3000) -> int:
    """``lcmL_eq``: ``lcmL s`` is the lcm of the moduli, as ``List.foldr``.

    >>> lcmL([(4, 1), (6, 3)])
    12
    """
    for s in _systems(n_cases, 9):
        acc = 1
        for m, _ in reversed(s):
            acc = lcm(m, acc)
        ensure(lcmL(s) == acc, s)
    return n_cases


@theorem("Bridge.crt_general_modEq", SEC_CRT)
def check_crt_general_modEq(n_cases: int = 700) -> int:
    """``crt_general_modEq``: for positive moduli, ``x ≡ rᵢ [MOD mᵢ]`` has a
    common solution iff the system is compatible, and solutions agree modulo
    the lcm of the moduli.

    >>> [x for x in range(24) if all(mod_eq(x, r, m) for m, r in [(4, 1), (6, 3)])]
    [9, 21]
    """
    count = 0
    for s in _systems(n_cases, 10, top=10):
        L = finset_lcm(m for m, _ in s)
        sols = [x for x in range(2 * L) if all(mod_eq(x, r, m) for m, r in s)]
        compat = all(mod_eq(r, r2, gcd(m, m2)) for m, r in s for m2, r2 in s)
        ensure(bool(sols) == compat, s)
        ensure(all(mod_eq(x, y, L) for x in sols for y in sols), s)
        count += 1
    return count


@theorem("Bridge.chineseRemainder'_solves", SEC_CRT)
def check_chineseRemainder_prime_solves(bound: int = 16) -> int:
    """``chineseRemainder'_solves``: the hypothesis of Mathlib's
    ``Nat.chineseRemainder'`` is CRT.lean's ``Compatible``, and its value
    solves the system.

    >>> k = chinese_remainder_prime(4, 6, 1, 3); k, Solves(k, [(4, 1), (6, 3)])
    (9, True)
    """
    count = 0
    for a in range(1, bound):
        for b in range(1, bound):
            for r in range(0, 12, 2):
                for s in range(0, 12, 3):
                    if not mod_eq(r, s, gcd(a, b)):
                        continue
                    k = chinese_remainder_prime(a, b, r, s)
                    ensure(Compatible([(a, r), (b, s)]), a, b, r, s)
                    ensure(Solves(k, [(a, r), (b, s)]), a, b, r, s)
                    count += 1
    return count


# ---------------------------------------------------------------------------
# n coprime moduli
# ---------------------------------------------------------------------------


@theorem("Bridge.map_finRange_prod", SEC_CRT)
def check_map_finRange_prod(n_cases: int = 2000) -> int:
    """``map_finRange_prod``: the moduli ``ms[i]`` read over ``List.finRange``
    multiply to ``prod ms``.

    >>> mprod([3, 5, 7][i] for i in range(3)) == prod([3, 5, 7])
    True
    """
    rng = _rng(11)
    for _ in range(n_cases):
        ms = [rng.randint(0, 20) for _ in range(rng.randint(0, 5))]
        ensure(mprod([ms[i] for i in range(len(ms))]) == prod(ms), ms)
    return n_cases


@theorem("Bridge.crtList_eq_chineseRemainderOfList", SEC_CRT)
def check_crtList_eq_chineseRemainderOfList(n_lists: int = 300) -> int:
    """``crtList_eq_chineseRemainderOfList``: ``crtList ms rs`` is the value of
    Mathlib's ``Nat.chineseRemainderOfList``.

    >>> crtList([3, 5, 7], [2, 3, 2]), chinese_remainder_of_list([3, 5, 7], [2, 3, 2])
    (23, 23)
    """
    rng = _rng(12)
    count = 0
    for ms in _coprime_lists(n_lists, 13, max_len=3, top=11):
        for _ in range(4):
            rs = [rng.randint(0, 30) for _ in ms]
            ensure(crtList(ms, rs) == chinese_remainder_of_list(ms, rs), ms, rs)
            count += 1
    return count


# ---------------------------------------------------------------------------
# Integers
# ---------------------------------------------------------------------------


def _int_moduli(bound: int):
    for a in range(-bound, bound + 1):
        for b in range(-bound, bound + 1):
            if a != 0 and b != 0 and gcd(abs(a), abs(b)) == 1:
                yield a, b


@theorem("Bridge.crt_int_modEq", SEC_CRT)
def check_crt_int_modEq(bound: int = 7) -> int:
    """``crt_int_modEq``: for nonzero integers ``a, b`` with coprime absolute
    values, any ``r, s`` are reached (``x ≡ r [ZMOD a]``, ``x ≡ s [ZMOD b]``),
    and agreement mod ``a`` and ``b`` gives agreement mod ``a b``.

    >>> [x for x in range(15) if mod_eq(x, -1, -3) and mod_eq(x, 2, 5)]
    [2]
    """
    count = 0
    for a, b in _int_moduli(bound):
        M = abs(a * b)
        for r in range(-4, 5, 2):
            for s in range(-3, 4, 3):
                ensure(any(mod_eq(x, r, a) and mod_eq(x, s, b) for x in range(M)), a, b, r, s)
                count += 1
        for x in range(-6, 7, 2):
            for y in range(-9, 10, 3):
                if mod_eq(x, y, a) and mod_eq(x, y, b):
                    ensure(mod_eq(x, y, a * b), a, b, x, y)
                count += 1
    return count


def _int_systems(n_cases: int, seed: int):
    rng = _rng(seed)
    for ms in _coprime_lists(n_cases, seed, max_len=3, top=9):
        yield [(m, rng.randint(-25, 25)) for m in ms]


@theorem("Bridge.crtListInt_modEq", SEC_CRT)
def check_crtListInt_modEq(n_cases: int = 600) -> int:
    """``crtListInt_modEq``: ``n`` integer congruences with pairwise coprime
    positive moduli have a common solution in ``[ZMOD m]``.

    >>> next(x for x in range(105) if all(mod_eq(x, r, m) for m, r in [(3, -1), (5, 3), (7, -5)]))
    23
    """
    for s in _int_systems(n_cases, 14):
        M = mprod(m for m, _ in s)
        ensure(any(all(mod_eq(x, r, m) for m, r in s) for x in range(M)), s)
    return n_cases


@theorem("Bridge.crtListInt_modEq_unique", SEC_CRT)
def check_crtListInt_modEq_unique(n_cases: int = 400) -> int:
    """``crtListInt_modEq_unique``: if ``x ≡ y`` modulo every ``mᵢ`` (pairwise
    coprime), then ``x ≡ y`` modulo their product.

    >>> mod_eq(-97, 8, 105)
    True
    """
    rng = _rng(15)
    count = 0
    for ms in _coprime_lists(n_cases, 16, max_len=3, top=9):
        M = mprod(ms)
        for _ in range(10):
            x = rng.randint(-200, 200)
            y = x + M * rng.randint(-3, 3) if rng.random() < 0.5 else rng.randint(-200, 200)
            if all(mod_eq(x, y, m) for m in ms):
                ensure(mod_eq(x, y, M), ms, x, y)
            ensure(emod(x - y, M) == 0 or not all(mod_eq(x, y, m) for m in ms), ms, x, y)
            count += 1
    return count


# ---------------------------------------------------------------------------
# The vertical gap: a prime is always waiting (Bertrand's postulate)
# ---------------------------------------------------------------------------


@theorem("Bridge.exists_waiting_prime", SEC_GAP)
def check_exists_waiting_prime(bound: int = 6000) -> int:
    """``exists_waiting_prime``: for every ``x ≥ 3`` there is an odd prime
    ``p`` with ``x / 3 < p ≤ x``.

    >>> next(p for p in range(100 // 3 + 1, 101) if OddPrime(p))
    37
    """
    primes = [p for p in range(3, bound + 1) if nat_prime(p)]
    i = 0
    for x in range(3, bound):
        while primes[i] <= x // 3:
            i += 1
        ensure(primes[i] <= x and OddPrime(primes[i]), x)
    return bound - 3


@theorem("Bridge.waitingCount_pos", SEC_GAP)
def check_waitingCount_pos(bound: int = 400) -> int:
    """``waitingCount_pos``: for every ``x ≥ 3``, ``0 < waitingCount x``.

    >>> [waitingCount(x) for x in (3, 10, 100)]
    [1, 2, 14]
    """
    for x in range(3, bound):
        ensure(waitingCount(x) > 0, x)
    return bound - 3


@theorem("Bridge.primeCountR_lt_oddPrimeCount", SEC_GAP)
def check_primeCountR_lt_oddPrimeCount(bound: int = 150) -> int:
    """``primeCountR_lt_oddPrimeCount``: from ``x = 3`` on, the primes dividing
    ``R x`` are strictly fewer than the odd primes up to ``x``.

    >>> primeCountR(100), oddPrimeCount(100)
    (10, 24)
    """
    for x in range(3, bound):
        ensure(primeCountR(x) < oddPrimeCount(x), x)
    return bound - 3
