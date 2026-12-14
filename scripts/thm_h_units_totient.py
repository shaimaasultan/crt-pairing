"""Checks for CRT.lean: Theorem 4 as one ring isomorphism object
(``crtPiIso``), units of ℤ/n, counting lemmas for finite sums, and Euler's
totient ``φ(ab) = φ(a) φ(b)``.

14 theorems. Run them with ``python verify_all.py --module thm_h_units_totient``.
"""

from __future__ import annotations

import random
from itertools import permutations, product as cartesian

from crt_defs import crtIso, crtPiIso, pairList, prod, sumTo, totient
from lean_semantics import coprime, nmod
from registry import ensure, theorem
from thm_b_n_moduli import moduli_lists, pairwise_coprime
from thm_d_theorem5 import SAMPLE_FUNCTIONS


@theorem("ofFn_mod_eq_pairList", "Theorem 4 as one isomorphism object")
def check_ofFn_mod_eq_pairList(top: int = 7) -> int:
    """``ofFn_mod_eq_pairList``: the family ``i ↦ x % ms[i]``, as a list, is
    ``pairList ms x``.

    >>> [17 % m for m in [2, 3, 5]] == pairList([2, 3, 5], 17)
    True
    """
    n_cases = 0
    for ms in moduli_lists(top):
        for x in range(30):
            ensure([nmod(x, ms[i]) for i in range(len(ms))] == pairList(ms, x), ms, x)
            n_cases += 1
    return n_cases


@theorem("FinPiRingIso.bijective", "Theorem 4 as one isomorphism object")
def check_FinPiRingIso_bijective(top: int = 7) -> int:
    """``FinPiRingIso.bijective``: the map of a ``FinPiRingIso`` is a bijection.

    Checked on ``crtPiIso ms`` for every pairwise coprime positive list of up
    to 3 moduli below ``top``, with all structure laws on every element.

    >>> len({crtPiIso([2, 3, 5]).toFun(x) for x in range(30)})
    30
    """
    n_cases = 0
    for ms in moduli_lists(top, 3, positive=True):
        if not pairwise_coprime(ms):
            continue
        iso = crtPiIso(ms)
        ensure(iso.laws(), ms)
        images = {iso.toFun(x) for x in range(prod(ms))}
        ensure(images == set(cartesian(*[range(m) for m in ms])), ms)
        n_cases += 1
    return n_cases


@theorem("crtPiIso_example", "Theorem 4 as one isomorphism object")
def check_crtPiIso_example() -> int:
    """``crtPiIso_example``: in ℤ/30 ≅ ℤ/2 × ℤ/3 × ℤ/5, 17 ↦ (1, 2, 2) and back.

    >>> iso = crtPiIso([2, 3, 5]); iso.toFun(17), iso.invFun(iso.toFun(17))
    ((1, 2, 2), 17)
    """
    iso = crtPiIso([2, 3, 5])
    ensure(iso.toFun(17) == (1, 2, 2) and iso.invFun(iso.toFun(17)) == 17)
    return 2


# ---------------------------------------------------------------- units


def _is_unit(x: int, n: int) -> bool:
    """Is there ``y`` with ``x y % n = 1 % n``? (``y < n`` suffices.)"""
    return any(nmod(x * y, n) == nmod(1, n) for y in range(max(n, 1)))


@theorem("unit_iff_coprime", "units and Euler's totient")
def check_unit_iff_coprime(bound: int = 70) -> int:
    """``unit_iff_coprime``: for ``n > 0``, ``x`` has an inverse mod ``n``
    exactly when ``gcd(x, n) = 1``.

    >>> [x for x in range(10) if any(x * y % 10 == 1 for y in range(10))]
    [1, 3, 7, 9]
    """
    n_cases = 0
    for n in range(1, bound):
        for x in range(2 * n):
            ensure(_is_unit(x, n) == coprime(x, n), x, n)
            n_cases += 1
    return n_cases


@theorem("coprime_mod_iff", "units and Euler's totient")
def check_coprime_mod_iff(bound: int = 80) -> int:
    """``coprime_mod_iff``: ``gcd(x % a, a) = 1 ↔ gcd(x, a) = 1`` (any ``a``).

    >>> from math import gcd; gcd(23 % 10, 10), gcd(23, 10)
    (1, 1)
    """
    n_cases = 0
    for a in range(bound):
        for x in range(bound):
            ensure(coprime(nmod(x, a), a) == coprime(x, a), x, a)
            n_cases += 1
    return n_cases


@theorem("coprime_mul_iff", "units and Euler's totient")
def check_coprime_mul_iff(bound: int = 30) -> int:
    """``coprime_mul_iff``: ``gcd(x, a b) = 1 ↔ gcd(x, a) = 1 ∧ gcd(x, b) = 1``.

    >>> from math import gcd; gcd(7, 6), gcd(7, 2), gcd(7, 3)
    (1, 1, 1)
    """
    n_cases = 0
    for x in range(bound):
        for a in range(bound):
            for b in range(bound):
                ensure(coprime(x, a * b) == (coprime(x, a) and coprime(x, b)), x, a, b)
                n_cases += 1
    return n_cases


@theorem("crtIso_units", "units and Euler's totient")
def check_crtIso_units(bound: int = 13) -> int:
    """``crtIso_units``: for coprime ``a, b > 0``, ``x`` is a unit of ℤ/ab
    exactly when both parts of ``crtIso x`` are units of ℤ/a and ℤ/b.

    >>> crtIso(2, 5).toFun(3), crtIso(2, 5).toFun(4)
    ((1, 3), (0, 4))
    """
    n_cases = 0
    for a in range(1, bound):
        for b in range(1, bound):
            if not coprime(a, b):
                continue
            iso = crtIso(a, b)
            for x in range(a * b):
                r, s = iso.toFun(x)
                ensure(_is_unit(x, a * b) == (_is_unit(r, a) and _is_unit(s, b)),
                       a, b, x)
                n_cases += 1
    return n_cases


# ---------------------------------------------------------------- sums


@theorem("sumTo_update", "units and Euler's totient: counting lemmas")
def check_sumTo_update() -> int:
    """``sumTo_update``: if ``f`` and ``f'`` agree below ``n`` except at
    ``j < n``, then ``Σ f + f' j = Σ f' + f j``.

    >>> f = lambda i: i; f2 = lambda i: 10 if i == 2 else i
    >>> sumTo(f, 5) + f2(2), sumTo(f2, 5) + f(2)
    (20, 20)
    """
    n_cases = 0
    for f in SAMPLE_FUNCTIONS:
        for n in range(1, 12):
            for j in range(n):
                for new in (0, 3, 11):
                    f2 = (lambda i, f=f, j=j, new=new: new if i == j else f(i))
                    ensure(sumTo(f, n) + f2(j) == sumTo(f2, n) + f(j), n, j)
                    n_cases += 1
    return n_cases


@theorem("sumTo_perm", "units and Euler's totient: counting lemmas")
def check_sumTo_perm(max_n: int = 6) -> int:
    """``sumTo_perm``: reordering the terms by a permutation ``σ`` of
    ``0 … n-1`` does not change the sum.

    Checked for every permutation with ``n ≤ max_n`` and 8 sample functions.

    >>> f = [4, 1, 7].__getitem__; sumTo(lambda i: f([2, 0, 1][i]), 3), sumTo(f, 3)
    (12, 12)
    """
    n_cases = 0
    for f in SAMPLE_FUNCTIONS[:8]:
        for n in range(max_n + 1):
            for sigma in permutations(range(n)):
                ensure(sumTo(lambda i: f(sigma[i]), n) == sumTo(f, n), n, sigma)
                n_cases += 1
    return n_cases


@theorem("sumTo_append", "units and Euler's totient: counting lemmas")
def check_sumTo_append() -> int:
    """``sumTo_append``: ``Σ_{i<m+k} h i = Σ_{i<m} h i + Σ_{r<k} h (m + r)``.

    >>> sumTo(lambda i: i, 7), sumTo(lambda i: i, 3) + sumTo(lambda r: 3 + r, 4)
    (21, 21)
    """
    n_cases = 0
    for h in SAMPLE_FUNCTIONS:
        for m in range(10):
            for k in range(10):
                ensure(sumTo(h, m + k)
                       == sumTo(h, m) + sumTo(lambda r: h(m + r), k), m, k)
                n_cases += 1
    return n_cases


@theorem("sumTo_grid", "units and Euler's totient: counting lemmas")
def check_sumTo_grid() -> int:
    """``sumTo_grid``: summing over ``0 … ab-1`` equals summing the ``a × b``
    grid row by row: ``Σ_{s<b} Σ_{r<a} h(r + a s)``.

    >>> sumTo(lambda i: i, 6), sumTo(lambda s: sumTo(lambda r: r + 2 * s, 2), 3)
    (15, 15)
    """
    n_cases = 0
    for h in SAMPLE_FUNCTIONS:
        for a in range(6):
            for b in range(6):
                ensure(sumTo(h, a * b)
                       == sumTo(lambda s: sumTo(lambda r: h(r + a * s), a), b), a, b)
                n_cases += 1
    return n_cases


@theorem("sumTo_mul_left", "units and Euler's totient: counting lemmas")
def check_sumTo_mul_left() -> int:
    """``sumTo_mul_left``: ``Σ c · f i = c · Σ f i``.

    >>> sumTo(lambda i: 3 * i, 5), 3 * sumTo(lambda i: i, 5)
    (30, 30)
    """
    n_cases = 0
    for f in SAMPLE_FUNCTIONS:
        for cc in range(6):
            for n in range(12):
                ensure(sumTo(lambda i: cc * f(i), n) == cc * sumTo(f, n), cc, n)
                n_cases += 1
    return n_cases


# ---------------------------------------------------------------- totient


@theorem("totient_mul", "units and Euler's totient")
def check_totient_mul(bound: int = 45) -> int:
    """``totient_mul``: for coprime ``a, b > 0``, ``φ(a b) = φ(a) φ(b)``.

    >>> totient(10), totient(2) * totient(5)
    (4, 4)
    """
    n_cases = 0
    phi = [totient(n) for n in range(bound * bound)]
    for a in range(1, bound):
        for b in range(1, bound):
            if coprime(a, b):
                ensure(phi[a * b] == phi[a] * phi[b], a, b)
                n_cases += 1
    return n_cases


@theorem("totient_examples", "units and Euler's totient")
def check_totient_examples() -> int:
    """``totient_examples``: φ(10) = 4, φ(2) = 1, φ(5) = 4, φ(30) = 8,
    φ(3) = 2, φ(1) = 1; 3 · 7 ≡ 1 (mod 10); 4 is not coprime to 10.

    >>> [totient(n) for n in (10, 2, 5, 30, 3, 1)]
    [4, 1, 4, 8, 2, 1]
    """
    ensure([totient(n) for n in (10, 2, 5, 30, 3, 1)] == [4, 1, 4, 8, 2, 1])
    ensure(3 * 7 % 10 == 1 and not coprime(4, 10))
    return 8
