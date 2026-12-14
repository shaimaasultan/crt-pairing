"""Checks for CRT.lean: the ring isomorphism as one object (``crtIso``), the
CRT for two moduli that are not coprime, Theorem 2 by counting, and Theorem 4
as a ring isomorphism ``ℤ/M ≅ ℤ/m₁ × ⋯ × ℤ/mₙ`` (``pairList``, ``crtList``).

21 theorems. Run them with ``python verify_all.py --module thm_f_isomorphisms``.
"""

from __future__ import annotations

import random
from itertools import permutations, product as cartesian
from math import gcd, lcm

from crt_defs import (addL, crt, crtIso, crtList, mulL, pairList, prod)
from lean_semantics import coprime, nmod
from registry import ensure, theorem
from thm_b_n_moduli import moduli_lists, pairwise_coprime


def _coprime_pos_pairs(bound):
    return [(a, b) for a in range(1, bound) for b in range(1, bound)
            if coprime(a, b)]


# ---------------------------------------------------------------- crtIso


@theorem("FinRingIso.bijective", "ring isomorphism as one object")
def check_FinRingIso_bijective(bound: int = 10) -> int:
    """``FinRingIso.bijective``: the map of a ``FinRingIso`` is injective and
    surjective.

    Checked on ``crtIso a b`` for coprime ``1 ≤ a, b < bound``, together with
    every law of the structure (inverse, ``+``, ``·``, ``1``) on every element.

    >>> iso = crtIso(3, 4); sorted(iso.toFun(x) for x in range(12))[:4]
    [(0, 0), (0, 1), (0, 2), (0, 3)]
    """
    n_cases = 0
    for a, b in _coprime_pos_pairs(bound):
        iso = crtIso(a, b)
        ensure(iso.laws(), a, b)
        images = [iso.toFun(x) for x in range(a * b)]
        ensure(len(set(images)) == a * b, a, b)                       # injective
        ensure(set(images) == set(cartesian(range(a), range(b))), a, b)  # onto
        n_cases += 1
    return n_cases


@theorem("crtIso_example", "ring isomorphism as one object")
def check_crtIso_example() -> int:
    """``crtIso_example``: ``crtIso`` for ℤ/10 ≅ ℤ/2 × ℤ/5 sends 7 to (1, 2)
    and (0, 1) back to 6.

    >>> crtIso(2, 5).toFun(7), crtIso(2, 5).invFun((0, 1))
    ((1, 2), 6)
    """
    iso = crtIso(2, 5)
    ensure(iso.toFun(7) == (1, 2) and iso.invFun((0, 1)) == 6)
    return 2


# ---------------------------------------------------------------- §6 non-coprime


@theorem("crt_gen_necessary", "§6 CRT for non-coprime moduli")
def check_crt_gen_necessary(bound: int = 13) -> int:
    """``crt_gen_necessary``: if ``x ≡ r (mod a)`` and ``x ≡ s (mod b)``, then
    ``r ≡ s (mod gcd(a, b))``. Any ``a, b`` (0 included).

    >>> 9 % 4, 9 % 6, (1 - 3) % 2
    (1, 3, 0)
    """
    n_cases = 0
    for a in range(bound):
        for b in range(bound):
            G = gcd(a, b)
            for x in range(2 * bound):
                for r in range(bound):
                    for s in range(bound):
                        if nmod(x, a) == nmod(r, a) and nmod(x, b) == nmod(s, b):
                            ensure(nmod(r, G) == nmod(s, G), a, b, x, r, s)
                            n_cases += 1
    return n_cases


@theorem("crt_gen_sufficient", "§6 CRT for non-coprime moduli")
def check_crt_gen_sufficient(bound: int = 14) -> int:
    """``crt_gen_sufficient``: for ``a, b > 0`` with ``r ≡ s (mod gcd(a, b))``
    some ``x < a b`` has ``x ≡ r (mod a)`` and ``x ≡ s (mod b)``.

    >>> [x for x in range(24) if x % 4 == 1 and x % 6 == 3]
    [9, 21]
    """
    n_cases = 0
    for a in range(1, bound):
        for b in range(1, bound):
            G = gcd(a, b)
            for r in range(bound):
                for s in range(bound):
                    if r % G == s % G:
                        ensure(any(x % a == r % a and x % b == s % b
                                   for x in range(a * b)), a, b, r, s)
                        n_cases += 1
    return n_cases


@theorem("crt_general", "§6 CRT for non-coprime moduli")
def check_crt_general(bound: int = 13) -> int:
    """``crt_general``: for ``a, b > 0``, the system ``x ≡ r (mod a)``,
    ``x ≡ s (mod b)`` is solvable iff ``r ≡ s (mod gcd(a, b))``, and any two
    solutions agree mod ``lcm(a, b)``.

    Solvability is decided by searching ``x < lcm(a, b)``; that is enough,
    since ``x % a`` and ``x % b`` depend only on ``x mod lcm(a, b)``.

    >>> [x for x in range(48) if x % 4 == 1 and x % 6 == 3]
    [9, 21, 33, 45]
    """
    n_cases = 0
    for a in range(1, bound):
        for b in range(1, bound):
            G, L = gcd(a, b), lcm(a, b)
            for r in range(bound):
                for s in range(bound):
                    sols = [x for x in range(3 * L)
                            if x % a == r % a and x % b == s % b]
                    ensure(bool(sols) == (r % G == s % G), a, b, r, s)
                    ensure(len({x % L for x in sols}) <= 1, a, b, r, s)
                    n_cases += 1
    return n_cases


@theorem("crt_general_examples", "§6 CRT for non-coprime moduli")
def check_crt_general_examples() -> int:
    """``crt_general_examples``: 9 solves ``x ≡ 1 (mod 4)``, ``x ≡ 3 (mod 6)``;
    ``x ≡ 1 (mod 4)``, ``x ≡ 2 (mod 6)`` has no solution (1, 2 differ mod 2).

    >>> [x for x in range(12) if x % 4 == 1 and x % 6 == 2]
    []
    """
    ensure(9 % 4 == 1 and 9 % 6 == 3 and 1 % gcd(4, 6) != 2 % gcd(4, 6))
    ensure(not any(x % 4 == 1 and x % 6 == 2 for x in range(lcm(4, 6))))
    return 2


# ---------------------------------------------------------------- §5 counting


@theorem("inj_surj", "§5 Theorem 2 by counting")
def check_inj_surj(max_n: int = 5, trials: int = 3000) -> int:
    """``inj_surj``: a map from ``{0, …, n-1}`` to itself that is injective is
    also surjective (the pigeonhole step of the counting proof).

    Checked for every map with ``n ≤ max_n`` (exhaustively: ``nⁿ`` maps) and
    on random injective maps for larger ``n``.

    >>> sorted([3, 0, 2, 1]) == list(range(4))
    True
    """
    n_cases = 0
    for n in range(max_n + 1):
        for f in cartesian(range(n), repeat=n):
            if len(set(f)) == n:
                ensure(set(f) == set(range(n)), f)
            n_cases += 1
    rng = random.Random(7)
    for _ in range(trials):
        n = rng.randrange(6, 40)
        f = list(range(n))
        rng.shuffle(f)
        ensure(set(f) == set(range(n)), n)
        n_cases += 1
    return n_cases


@theorem("cell_lt", "§5 Theorem 2 by counting")
def check_cell_lt(bound: int = 30) -> int:
    """``cell_lt``: for ``r < a`` and ``s < b``, the cell ``r + a s`` is ``< a b``.

    >>> 1 + 2 * 4 < 2 * 5
    True
    """
    n_cases = 0
    for a in range(1, bound):
        for b in range(1, bound):
            for r in range(a):
                for s in range(b):
                    ensure(r + a * s < a * b, a, b, r, s)
                    n_cases += 1
    return n_cases


@theorem("cell_inj", "§5 Theorem 2 by counting")
def check_cell_inj(bound: int = 16) -> int:
    """``cell_inj``: for ``r, r' < a``, ``r + a s = r' + a s'`` forces
    ``r = r'`` and ``s = s'``.

    >>> divmod(1 + 2 * 4, 2)
    (4, 1)
    """
    n_cases = 0
    for a in range(1, bound):
        cells = {}
        for r in range(a):
            for s in range(bound):
                key = r + a * s
                ensure(key not in cells, a, r, s, cells.get(key))
                cells[key] = (r, s)
                n_cases += 1
    return n_cases


@theorem("crt_exists_by_counting", "§5 Theorem 2 by counting")
def check_crt_exists_by_counting(bound: int = 16) -> int:
    """``crt_exists_by_counting``: for coprime ``a, b > 0``, any ``(r, s)`` is
    reached by some ``x < a b``, proved as in the paper: ``x ↦ (x % a, x % b)``
    is injective on ``a b`` numbers, so it hits all ``a b`` pairs.

    >>> len({(x % 3, x % 4) for x in range(12)})
    12
    """
    n_cases = 0
    for a, b in _coprime_pos_pairs(bound):
        hit = {(x % a, x % b) for x in range(a * b)}
        ensure(len(hit) == a * b, a, b)
        for r in range(bound):
            for s in range(bound):
                ensure((r % a, s % b) in hit, a, b, r, s)
                n_cases += 1
    return n_cases


# ---------------------------------------------------------------- Theorem 4 iso


@theorem("pairList_mod", "Theorem 4 as a ring isomorphism")
def check_pairList_mod(top: int = 7) -> int:
    """``pairList_mod``: if ``prod ms`` divides ``N``,
    ``pairList ms (x % N) = pairList ms x``.

    Checked for all lists of up to 3 moduli below ``top`` (0 included),
    ``N`` the first multiples of ``prod ms`` (``N = 0`` included), ``x < 50``.

    >>> pairList([2, 3], 47 % 12), pairList([2, 3], 47)
    ([1, 2], [1, 2])
    """
    n_cases = 0
    for ms in moduli_lists(top):
        P = prod(ms)
        for N in {0, P, 2 * P, 3 * P}:
            for x in range(50):
                ensure(pairList(ms, nmod(x, N)) == pairList(ms, x), ms, N, x)
                n_cases += 1
    return n_cases


@theorem("pairList_add_raw", "Theorem 4 as a ring isomorphism")
def check_pairList_add_raw(top: int = 6) -> int:
    """``pairList_add_raw``: ``pairList ms (x + y) = addL ms (pairList ms x)
    (pairList ms y)``.

    >>> pairList([2, 3, 5], 7 + 11), addL([2, 3, 5], [1, 1, 2], [1, 2, 1])
    ([0, 0, 3], [0, 0, 3])
    """
    n_cases = 0
    for ms in moduli_lists(top):
        for x in range(0, 30, 2):
            for y in range(0, 30, 3):
                ensure(pairList(ms, x + y)
                       == addL(ms, pairList(ms, x), pairList(ms, y)), ms, x, y)
                n_cases += 1
    return n_cases


@theorem("pairList_mul_raw", "Theorem 4 as a ring isomorphism")
def check_pairList_mul_raw(top: int = 6) -> int:
    """``pairList_mul_raw``: ``pairList ms (x y) = mulL ms (pairList ms x)
    (pairList ms y)``.

    >>> pairList([2, 3, 5], 7 * 11), mulL([2, 3, 5], [1, 1, 2], [1, 2, 1])
    ([1, 2, 2], [1, 2, 2])
    """
    n_cases = 0
    for ms in moduli_lists(top):
        for x in range(0, 30, 2):
            for y in range(0, 30, 3):
                ensure(pairList(ms, x * y)
                       == mulL(ms, pairList(ms, x), pairList(ms, y)), ms, x, y)
                n_cases += 1
    return n_cases


@theorem("pairList_add", "Theorem 4 as a ring isomorphism")
def check_pairList_add(top: int = 6) -> int:
    """``pairList_add``: ``pairList ms ((x + y) % prod ms) = addL ms
    (pairList ms x) (pairList ms y)``.

    >>> pairList([2, 3, 5], (17 + 20) % 30), addL([2, 3, 5], [1, 2, 2], [0, 2, 0])
    ([1, 1, 2], [1, 1, 2])
    """
    n_cases = 0
    for ms in moduli_lists(top):
        P = prod(ms)
        for x in range(0, 30, 2):
            for y in range(0, 30, 3):
                ensure(pairList(ms, nmod(x + y, P))
                       == addL(ms, pairList(ms, x), pairList(ms, y)), ms, x, y)
                n_cases += 1
    return n_cases


@theorem("pairList_mul", "Theorem 4 as a ring isomorphism")
def check_pairList_mul(top: int = 6) -> int:
    """``pairList_mul``: ``pairList ms ((x y) % prod ms) = mulL ms
    (pairList ms x) (pairList ms y)``.

    >>> pairList([2, 3, 5], 7 * 11 % 30)
    [1, 2, 2]
    """
    n_cases = 0
    for ms in moduli_lists(top):
        P = prod(ms)
        for x in range(0, 30, 2):
            for y in range(0, 30, 3):
                ensure(pairList(ms, nmod(x * y, P))
                       == mulL(ms, pairList(ms, x), pairList(ms, y)), ms, x, y)
                n_cases += 1
    return n_cases


@theorem("pairList_one", "Theorem 4 as a ring isomorphism")
def check_pairList_one(top: int = 8) -> int:
    """``pairList_one``: ``pairList ms (1 % prod ms) = [1 % m for m in ms]``.

    >>> pairList([2, 3, 5], 1 % 30), pairList([1, 3], 1 % 3)
    ([1, 1, 1], [0, 1])
    """
    n_cases = 0
    for ms in moduli_lists(top, 4):
        ensure(pairList(ms, nmod(1, prod(ms))) == [nmod(1, m) for m in ms], ms)
        n_cases += 1
    return n_cases


@theorem("pairList_length", "Theorem 4 as a ring isomorphism")
def check_pairList_length(top: int = 6) -> int:
    """``pairList_length``: ``pairList ms x`` has as many entries as ``ms``.

    >>> len(pairList([2, 3, 5, 7], 100))
    4
    """
    n_cases = 0
    for ms in moduli_lists(top, 4):
        for x in range(10):
            ensure(len(pairList(ms, x)) == len(ms), ms, x)
            n_cases += 1
    return n_cases


@theorem("crtList_pairList", "Theorem 4 as a ring isomorphism")
def check_crtList_pairList(top: int = 10) -> int:
    """``crtList_pairList``: for pairwise coprime positive ``ms`` and
    ``x < prod ms``, ``crtList ms (pairList ms x) = x``.

    >>> crtList([2, 3, 5], pairList([2, 3, 5], 17))
    17
    """
    n_cases = 0
    for ms in moduli_lists(top, 3, positive=True):
        if not pairwise_coprime(ms):
            continue
        for x in range(prod(ms)):
            ensure(crtList(ms, pairList(ms, x)) == x, ms, x)
            n_cases += 1
    return n_cases


@theorem("pairList_crtList", "Theorem 4 as a ring isomorphism")
def check_pairList_crtList(top: int = 10) -> int:
    """``pairList_crtList``: for pairwise coprime positive ``ms`` and ``rs``
    with ``rs[i] < ms[i]``, ``pairList ms (crtList ms rs) = rs``.

    >>> pairList([3, 4, 5], crtList([3, 4, 5], [1, 2, 3]))
    [1, 2, 3]
    """
    n_cases = 0
    for ms in moduli_lists(top, 3, positive=True):
        if not pairwise_coprime(ms):
            continue
        for rs in cartesian(*[range(m) for m in ms]):
            ensure(pairList(ms, crtList(ms, list(rs))) == list(rs), ms, rs)
            n_cases += 1
    return n_cases


@theorem("crtList_ring_iso", "Theorem 4 as a ring isomorphism")
def check_crtList_ring_iso(top: int = 7) -> int:
    """``crtList_ring_iso``: for pairwise coprime positive ``ms``, the six facts
    together: ``crtList ∘ pairList = id`` below ``prod ms``, ``pairList ∘
    crtList = id`` on reduced ``rs``, ``crtList < prod ms``, and ``pairList``
    respects ``+``, ``·`` and ``1``.

    Checked exhaustively for pairwise coprime positive lists of up to 3 moduli
    below ``top``.

    >>> mulL([2, 3, 5], pairList([2, 3, 5], 7), pairList([2, 3, 5], 11))
    [1, 2, 2]
    """
    n_cases = 0
    for ms in moduli_lists(top, 3, positive=True):
        if not pairwise_coprime(ms):
            continue
        P = prod(ms)
        for x in range(P):
            ensure(crtList(ms, pairList(ms, x)) == x)
            for y in range(P):
                ensure(pairList(ms, (x + y) % P)
                       == addL(ms, pairList(ms, x), pairList(ms, y)))
                ensure(pairList(ms, (x * y) % P)
                       == mulL(ms, pairList(ms, x), pairList(ms, y)))
        for rs in cartesian(*[range(m) for m in ms]):
            ensure(pairList(ms, crtList(ms, list(rs))) == list(rs))
            ensure(crtList(ms, list(rs)) < P)
        ensure(pairList(ms, 1 % P) == [1 % m for m in ms])
        n_cases += 1
    return n_cases


@theorem("crtList_ring_iso_example", "Theorem 4 as a ring isomorphism")
def check_crtList_ring_iso_example() -> int:
    """``crtList_ring_iso_example``: in ℤ/30 ≅ ℤ/2 × ℤ/3 × ℤ/5, 7 · 11 = 77 ≡ 17
    matches [1, 1, 2] · [1, 2, 1] = [1, 2, 2].

    >>> pairList([2, 3, 5], 7), pairList([2, 3, 5], 11), crtList([2, 3, 5], [1, 2, 2])
    ([1, 1, 2], [1, 2, 1], 17)
    """
    ensure(pairList([2, 3, 5], 7) == [1, 1, 2])
    ensure(pairList([2, 3, 5], 11) == [1, 2, 1])
    ensure(mulL([2, 3, 5], [1, 1, 2], [1, 2, 1]) == [1, 2, 2])
    ensure(crtList([2, 3, 5], [1, 2, 2]) == 17 and (7 * 11) % 30 == 17)
    return 4
