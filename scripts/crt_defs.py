"""The 47 definitions of CRT.lean, as Python functions and classes.

Every definition keeps its Lean name, so ``crtList`` in CRT.lean is
``crtList`` here. ``UnitsMod.mul`` becomes ``UnitsMod_mul``. Each one computes
exactly what the Lean definition computes, using Lean's arithmetic from
``lean_semantics`` (``x % 0 = x``, truncated subtraction, Euclidean ``%`` on
integers).

Each docstring says what the definition is, how to call it, and gives
examples. The examples are doctests: ``python -m doctest crt_defs.py`` runs
them, and ``verify_all.py`` runs them too.

The table ``LEAN_DEFINITIONS`` at the end maps each Lean name to its Python
object; ``verify_all.py --coverage`` uses it to show that all 46 are here.

Contents, in the order of CRT.lean
----------------------------------
§7 digits ............ shrink, unpair25
§11 n moduli ......... prod
computing k .......... xgcd, crt, crtList
ring iso ............. pair, addP, mulP
Appendix A checks .... idemCheck, tupleCount
§13 g(x) ............. fact, oddProd, g, modInv, gMod
Theorem 5 ............ sumTo, prodTo, Prime, v, OddPrime, oddLcm, N, e, R, c, Sfac
bundled isos ......... FinRingIso, crtIso, pairList, addL, mulL,
                       FinPiRingIso, crtPiIso
units / totient ...... totient, UnitsMod, UnitsMod_mul, FinUnitsIso, crtUnitsIso
non-coprime n ........ lcmL, Solves, Compatible
families ............. prodFin
"""

from __future__ import annotations

from itertools import product as cartesian
from typing import Callable, Sequence

from lean_semantics import coprime, dvd, emod, gcd, lcm, ndiv, nmod, to_nat, tsub

# ---------------------------------------------------------------------------
# §7. Back to digits
# ---------------------------------------------------------------------------


def shrink(m: int, ds: Sequence[int]) -> list[int]:
    """``shrink m ds``: replace every digit ``d`` of ``ds`` by ``d % m``.

    This is the paper's "shrinking" ``f_m`` applied digit by digit.

    >>> shrink(2, [2, 6, 8, 8])
    [0, 0, 0, 0]
    >>> shrink(5, [2, 6, 8, 8])
    [2, 1, 3, 3]
    """
    return [nmod(d, m) for d in ds]


def unpair25(rows: Sequence[int], cols: Sequence[int]) -> list[int]:
    """``unpair25 rows cols``: rebuild digits from their remainders mod 2 and 5.

    Digit by digit it computes ``(5 r + 6 c) % 10``. 5 and 6 are the
    idempotents for the pair (2, 5). Lists of unequal length are cut to the
    shorter, as Lean's ``List.zipWith`` does.

    >>> unpair25([0, 0, 0, 0], [2, 1, 3, 3])
    [2, 6, 8, 8]
    >>> unpair25(shrink(2, [3, 1, 4]), shrink(5, [3, 1, 4]))
    [3, 1, 4]
    """
    return [(5 * r + 6 * c) % 10 for r, c in zip(rows, cols)]


# ---------------------------------------------------------------------------
# §11. n moduli
# ---------------------------------------------------------------------------


def prod(ms: Sequence[int]) -> int:
    """``prod ms``: the product ``m₁ m₂ ⋯ mₙ`` of a list; ``prod [] = 1``.

    >>> prod([2, 3, 5]), prod([])
    (30, 1)
    """
    out = 1
    for m in ms:
        out *= m
    return out


# ---------------------------------------------------------------------------
# Computing k: extended Euclid and an explicit CRT solution
# ---------------------------------------------------------------------------


def xgcd(m: int, n: int) -> tuple[int, int]:
    """``xgcd m n``: integers ``(x, y)`` with ``x m + y n = gcd(m, n)``.

    The extended Euclidean algorithm, by the same recursion as in Lean:
    ``xgcd 0 n = (0, 1)``, and otherwise it recurses on ``(n % m, m)``.

    >>> xgcd(2, 5)
    (-2, 1)
    >>> x, y = xgcd(240, 46); x * 240 + y * 46
    2
    """
    if m == 0:
        return (0, 1)
    p = xgcd(n % m, m)
    return (p[1] - p[0] * (n // m), p[0])


def crt(a: int, b: int, r: int, s: int) -> int:
    """``crt a b r s``: the number below ``a b`` with remainder ``r`` mod ``a``
    and ``s`` mod ``b``, for coprime ``a, b > 0`` (Theorem 2).

    With ``(x, y) = xgcd a b`` it returns ``(y b r + x a s) mod a b``. The
    numbers ``y b`` and ``x a`` are the two idempotents.

    >>> crt(2, 5, 1, 2)          # §3: the digit 7
    7
    >>> crt(3, 4, 0, 2), crt(3, 4, 2, 0)
    (6, 8)
    """
    x, y = xgcd(a, b)
    return to_nat(emod(y * b * r + x * a * s, a * b))


def crtList(ms: Sequence[int], rs: Sequence[int]) -> int:
    """``crtList ms rs``: the CRT for a list of moduli (Theorem 4).

    It returns the number below ``prod ms`` with remainder ``rs[i]`` modulo
    ``ms[i]`` for every ``i``, when the moduli are pairwise coprime and
    positive. It folds ``crt`` from the right:
    ``crtList (m :: ms) (r :: rs) = crt m (prod ms) r (crtList ms rs)``.

    >>> crtList([2, 3, 5], [0, 0, 3])      # §9: 2688 mod 30
    18
    >>> crtList([3, 4, 5], [1, 2, 3])      # §10
    58
    """
    if not ms or not rs:
        return 0
    return crt(ms[0], prod(ms[1:]), rs[0], crtList(ms[1:], rs[1:]))


# ---------------------------------------------------------------------------
# The ring isomorphism ℤ/ab ≅ ℤ/a × ℤ/b
# ---------------------------------------------------------------------------


def pair(a: int, b: int, x: int) -> tuple[int, int]:
    """``pair a b x = (x % a, x % b)``: the pairing map ``ℤ/ab → ℤ/a × ℤ/b``.

    >>> pair(2, 5, 7)
    (1, 2)
    """
    return (nmod(x, a), nmod(x, b))


def addP(a: int, b: int, p: tuple[int, int], q: tuple[int, int]) -> tuple[int, int]:
    """``addP a b p q``: componentwise addition in ``ℤ/a × ℤ/b``.

    >>> addP(2, 5, (1, 2), (1, 4))
    (0, 1)
    """
    return (nmod(p[0] + q[0], a), nmod(p[1] + q[1], b))


def mulP(a: int, b: int, p: tuple[int, int], q: tuple[int, int]) -> tuple[int, int]:
    """``mulP a b p q``: componentwise multiplication in ``ℤ/a × ℤ/b``.

    >>> mulP(2, 5, (1, 2), (0, 3))     # 7 · 8 = 56 ≡ 6, and pair 2 5 6 = (0, 1)
    (0, 1)
    """
    return (nmod(p[0] * q[0], a), nmod(p[1] * q[1], b))


# ---------------------------------------------------------------------------
# Appendix A checks
# ---------------------------------------------------------------------------


def idemCheck(ms: Sequence[int], es: Sequence[int]) -> bool:
    """``idemCheck ms es``: are ``es`` the idempotents for the moduli ``ms``?

    With ``M = prod ms`` it checks, as the Lean definition does:
    * ``es[i] % ms[j]`` is 1 when ``i = j`` and 0 otherwise;
    * ``es[i] es[j] % M`` is ``es[i]`` when ``i = j`` and 0 otherwise;
    * ``Σ es[i] % M = 1``;
    * every ``x < M`` is rebuilt: ``Σ es[i] (x % ms[i]) % M = x``.
    ``es[i]!`` in Lean reads 0 beyond the end of a list, and so does this.

    >>> idemCheck([2, 3, 5], [15, 10, 6])
    True
    >>> idemCheck([2, 3, 5], [15, 10, 7])
    False
    """
    M, n = prod(ms), len(ms)

    def at(xs, i):
        return xs[i] if i < len(xs) else 0

    if len(es) != n:
        return False
    for i in range(n):
        for j in range(n):
            if nmod(at(es, i), at(ms, j)) != (1 if i == j else 0):
                return False
            if nmod(at(es, i) * at(es, j), M) != (at(es, i) if i == j else 0):
                return False
    if nmod(sum(es), M) != 1:
        return False
    return all(nmod(sum(e * nmod(x, m) for e, m in zip(es, ms)), M) == x
               for x in range(M))


def tupleCount(ms: Sequence[int]) -> int:
    """``tupleCount ms``: how many different remainder tuples the ten digits give.

    The digits are told apart by the moduli ``ms`` exactly when this is 10.

    >>> tupleCount([2, 5]), tupleCount([2, 3]), tupleCount([2, 4])
    (10, 6, 4)
    """
    return len({tuple(nmod(d, m) for m in ms) for d in range(10)})


# ---------------------------------------------------------------------------
# §13. The odd product g(x)
# ---------------------------------------------------------------------------


def fact(n: int) -> int:
    """``fact n = n!``.

    >>> fact(0), fact(5)
    (1, 120)
    """
    out = 1
    for i in range(2, n + 1):
        out *= i
    return out


def oddProd(k: int) -> int:
    """``oddProd k = 1 · 3 · 5 ⋯ (2k + 1)``.

    >>> oddProd(0), oddProd(3)
    (1, 105)
    """
    out = 1
    for j in range(k + 1):
        out *= 2 * j + 1
    return out


def g(x: int) -> int:
    """``g x``: the product of the odd numbers ``≤ x`` (the paper's ``g(x)``).

    Defined as ``oddProd ((x - 1) / 2)`` with Lean's ``-`` and ``/``, so
    ``g 0 = g 1 = 1``.

    >>> [g(x) for x in range(9)]
    [1, 1, 1, 3, 3, 15, 15, 105, 105]
    """
    return oddProd(tsub(x, 1) // 2)


def modInv(a: int, n: int) -> int:
    """``modInv a n``: an inverse of ``a`` modulo ``n``, from ``xgcd``.

    When ``gcd(a, n) = 1`` and ``n > 0``, ``a · modInv a n ≡ 1 (mod n)``.

    >>> modInv(3, 10), 3 * modInv(3, 10) % 10
    (7, 1)
    """
    return to_nat(emod(xgcd(a, n)[0], n))


def gMod(x: int, n: int) -> int:
    """``gMod x n``: ``g(x) mod n`` from ``x! / (2^⌊x/2⌋ ⌊x/2⌋!)``, computed in ℤ/n.

    It multiplies ``x! mod n`` by the inverse of the even part. This equals
    ``g x % n`` when the even part is coprime to ``n`` (``gMod_spec``).

    >>> gMod(7, 11), g(7) % 11
    (6, 6)
    """
    return nmod(nmod(fact(x), n) * modInv(2 ** (x // 2) * fact(x // 2), n), n)


# ---------------------------------------------------------------------------
# Theorem 5: finite sums and products, primes, exponents
# ---------------------------------------------------------------------------


def sumTo(f: Callable[[int], int], n: int) -> int:
    """``sumTo f n = f 0 + f 1 + ⋯ + f (n-1)``.

    >>> sumTo(lambda i: i, 5)
    10
    """
    return sum(f(i) for i in range(n))


def prodTo(f: Callable[[int], int], n: int) -> int:
    """``prodTo f n = f 0 · f 1 ⋯ f (n-1)``; the empty product is 1.

    >>> prodTo(lambda i: i + 1, 5)
    120
    """
    out = 1
    for i in range(n):
        out *= f(i)
    return out


def Prime(p: int) -> bool:
    """``Prime p``: ``p ≥ 2`` and no ``d`` with ``2 ≤ d < p`` divides ``p``.

    (Lean also gives an instance deciding it; here it is just a function.)

    >>> [p for p in range(20) if Prime(p)]
    [2, 3, 5, 7, 11, 13, 17, 19]
    """
    return p >= 2 and all(p % d != 0 for d in range(2, p))


def v(p: int, m: int) -> int:
    """``v p m``: the exponent of ``p`` in ``m`` (how often ``p`` divides ``m``).

    It is 0 unless ``p > 1`` and ``m > 0``, as in Lean.

    >>> v(2, 360), v(3, 360), v(5, 360), v(7, 360), v(2, 0)
    (3, 2, 1, 0, 0)
    """
    k = 0
    while p > 1 and m > 0 and m % p == 0:
        m //= p
        k += 1
    return k


def OddPrime(p: int) -> bool:
    """``OddPrime p``: ``p`` is a prime and odd.

    >>> [p for p in range(20) if OddPrime(p)]
    [3, 5, 7, 11, 13, 17, 19]
    """
    return Prime(p) and p % 2 == 1


def oddLcm(x: int) -> int:
    """``oddLcm x``: the lcm of the odd numbers ``1, 3, …, ≤ x``.

    >>> [oddLcm(x) for x in (1, 3, 5, 9, 15)]
    [1, 3, 15, 315, 45045]
    """
    out = 1
    for k in range(1, x + 1):
        if k % 2 == 1:
            out = lcm(out, k)
    return out


def N(p: int, i: int, x: int) -> int:
    """``N p i x = (x / pⁱ + 1) / 2``: the number of odd multiples of ``pⁱ`` up to ``x``.

    >>> N(3, 1, 27), N(3, 2, 27), N(3, 3, 27)
    (5, 2, 1)
    """
    return (ndiv(x, p ** i) + 1) // 2


def e(p: int, x: int) -> int:
    """``e p x = Σ_{i ≥ 1} max(Nᵢ - 1, 0)``: the exponent of ``p`` in ``R x``.

    The sum runs over ``i = 1 … x``; terms with ``pⁱ > x`` are 0.

    >>> e(3, 27), e(5, 27), e(7, 27), e(11, 27)
    (5, 2, 1, 0)
    """
    return sumTo(lambda i: tsub(N(p, i + 1, x), 1), x)


def R(x: int) -> int:
    """``R x = ∏_{p ≤ x odd prime} p ^ e p x``: the ratio ``g(x) / oddLcm(x)``.

    Theorem 5 (``g_eq_oddLcm_mul_R``) says ``g x = oddLcm x · R x``.

    >>> [R(x) for x in (8, 9, 15, 21, 27)]
    [1, 3, 45, 945, 42525]
    """
    return prodTo(lambda p: p ** e(p, x) if OddPrime(p) else 1, x + 1)


def c(p: int, x: int) -> int:
    """``c p x``: how many ``i ≥ 1`` have ``pⁱ ∣ x + 1`` and ``pⁱ ≤ x``.

    It is how much ``e p`` grows from ``x`` to ``x + 1`` at odd ``x + 1``.

    >>> c(3, 26), c(3, 8), c(5, 24)
    (2, 1, 1)
    """
    return sumTo(lambda i: 1 if dvd(p ** (i + 1), x + 1) and p ** (i + 1) <= x
                 else 0, x)


def Sfac(x: int) -> int:
    """``Sfac x = ∏_{p odd prime} p ^ c p x``: the factor ``R`` gains at ``x + 1``.

    ``Sfac_eq_gcd`` shows it is ``gcd(oddLcm x, x + 1)`` when ``x + 1`` is odd.

    >>> Sfac(26), Sfac(14), Sfac(10)
    (9, 15, 1)
    """
    return prodTo(lambda p: p ** c(p, x) if OddPrime(p) else 1, x + 1)


# ---------------------------------------------------------------------------
# Bundled isomorphisms
# ---------------------------------------------------------------------------



def oddPrimeCount(n: int) -> int:
    """``oddPrimeCount n``: the number of odd primes ``p ≤ n``.

    The staircase that steps up by one at each odd prime.

    >>> [oddPrimeCount(n) for n in (2, 3, 5, 7, 33, 97)]
    [0, 1, 2, 3, 10, 24]
    """
    return sumTo(lambda p: 1 if OddPrime(p) else 0, n + 1)


def primeCountR(x: int) -> int:
    """``primeCountR x``: the number of distinct primes dividing ``R x``.

    By ``primeCountR_eq`` it equals ``oddPrimeCount(x // 3)``.

    >>> [primeCountR(x) for x in (8, 9, 15, 21, 100)]
    [0, 1, 2, 3, 10]
    """
    r = R(x)
    return sumTo(lambda p: 1 if Prime(p) and r % p == 0 else 0, x + 1)


def primeCountRPow(j: int, x: int) -> int:
    """``primeCountRPow j x``: the number of primes ``p`` with ``p ^ j ∣ R x``.

    By ``primeCountRPow_eq`` it equals ``oddPrimeCount(x // (2j + 1))`` for
    ``1 ≤ j ≤ 4``: the staircases stepping at ``3P``, ``5P``, ``7P``, ``9P``.

    >>> [primeCountRPow(2, x) for x in (14, 15, 25, 35, 100)]
    [0, 1, 2, 3, 7]
    """
    r = R(x)
    return sumTo(lambda p: 1 if Prime(p) and r % (p ** j) == 0 else 0, x + 1)

class FinRingIso:
    """``FinRingIso n a b``: a ring isomorphism ``ℤ/n ≅ ℤ/a × ℤ/b``.

    In Lean it is a structure: ``toFun``, ``invFun``, and proofs that they are
    inverse and respect ``+``, ``·`` and ``1``. Here the proofs become the
    method ``laws()``, which checks each of them on every element.

    >>> iso = crtIso(2, 5)
    >>> iso.toFun(7), iso.invFun((0, 1))
    ((1, 2), 6)
    >>> iso.laws()
    True
    """

    def __init__(self, n, a, b, toFun, invFun):
        self.n, self.a, self.b = n, a, b
        self.toFun, self.invFun = toFun, invFun

    def laws(self) -> bool:
        n, a, b, f, h = self.n, self.a, self.b, self.toFun, self.invFun
        dom = range(n)
        cod = list(cartesian(range(a), range(b)))
        return (all(h(f(x)) == x for x in dom)                          # left_inv
                and all(f(h(p)) == p for p in cod)                      # right_inv
                and all(f((x + y) % n) == ((f(x)[0] + f(y)[0]) % a,     # map_add
                                           (f(x)[1] + f(y)[1]) % b)
                        for x in dom for y in dom)
                and all(f((x * y) % n) == ((f(x)[0] * f(y)[0]) % a,     # map_mul
                                           (f(x)[1] * f(y)[1]) % b)
                        for x in dom for y in dom)
                and all(f(x) == (1 % a, 1 % b)                          # map_one
                        for x in dom if x == 1 % n))


def waitingCount(x: int) -> int:
    """``waitingCount x``: the number of odd primes ``p`` with ``x // 3 < p ≤ x``.

    These have entered the lcm but not yet the ratio ``R x``; it is the gap
    ``oddPrimeCount(x) - primeCountR(x)``.

    >>> [waitingCount(x) for x in (3, 11, 25, 53, 100)]
    [1, 3, 5, 9, 14]
    """
    return sumTo(lambda p: 1 if OddPrime(p) and x // 3 < p else 0, x + 1)


def crtIso(a: int, b: int) -> FinRingIso:
    """``crtIso h ha hb``: the CRT as one ring isomorphism ``ℤ/ab ≅ ℤ/a × ℤ/b``.

    Needs ``gcd(a, b) = 1``, ``a > 0``, ``b > 0`` (Lean's ``h``, ``ha``, ``hb``).
    ``toFun x = (x % a, x % b)`` and ``invFun (r, s) = crt a b r s``.

    >>> crtIso(3, 4).toFun(11), crtIso(3, 4).invFun((2, 3))
    ((2, 3), 11)
    """
    assert coprime(a, b) and a > 0 and b > 0, "crtIso needs coprime a, b > 0"
    return FinRingIso(a * b, a, b,
                      lambda x: (x % a, x % b),
                      lambda p: crt(a, b, p[0], p[1]))


def pairList(ms: Sequence[int], x: int) -> list[int]:
    """``pairList ms x``: the list of remainders ``[x % m₁, …, x % mₙ]``.

    >>> pairList([2, 3, 5], 17)
    [1, 2, 2]
    """
    return [nmod(x, m) for m in ms]


def addL(ms: Sequence[int], rs: Sequence[int], ss: Sequence[int]) -> list[int]:
    """``addL ms rs ss``: entrywise ``(rᵢ + sᵢ) % mᵢ``, cut to the shortest list.

    >>> addL([2, 3, 5], [1, 1, 2], [1, 2, 1])
    [0, 0, 3]
    """
    return [nmod(r + s, m) for m, r, s in zip(ms, rs, ss)]


def mulL(ms: Sequence[int], rs: Sequence[int], ss: Sequence[int]) -> list[int]:
    """``mulL ms rs ss``: entrywise ``(rᵢ · sᵢ) % mᵢ``, cut to the shortest list.

    >>> mulL([2, 3, 5], [1, 1, 2], [1, 2, 1])   # 7 · 11 = 77 ≡ 17
    [1, 2, 2]
    """
    return [nmod(r * s, m) for m, r, s in zip(ms, rs, ss)]


class FinPiRingIso:
    """``FinPiRingIso n ms``: a ring isomorphism ``ℤ/n ≅ ℤ/m₁ × ⋯ × ℤ/mₖ``.

    Elements of the product are tuples ``(r₁, …, rₖ)`` with ``rᵢ < mᵢ``.
    ``laws()`` checks inverse, ``+``, ``·`` and ``1`` on every element.

    >>> iso = crtPiIso([2, 3, 5])
    >>> iso.toFun(17), iso.invFun((1, 2, 2)), iso.laws()
    ((1, 2, 2), 17, True)
    """

    def __init__(self, n, ms, toFun, invFun):
        self.n, self.ms = n, list(ms)
        self.toFun, self.invFun = toFun, invFun

    def laws(self) -> bool:
        n, ms, f, h = self.n, self.ms, self.toFun, self.invFun
        dom = range(n)
        cod = list(cartesian(*[range(m) for m in ms]))

        def op(u, w, o):
            return tuple(o(ui, wi) % m for ui, wi, m in zip(u, w, ms))

        return (all(h(f(x)) == x for x in dom)
                and all(f(h(p)) == p for p in cod)
                and all(f((x + y) % n) == op(f(x), f(y), lambda s, t: s + t)
                        for x in dom for y in dom)
                and all(f((x * y) % n) == op(f(x), f(y), lambda s, t: s * t)
                        for x in dom for y in dom)
                and all(f(x) == tuple(1 % m for m in ms)
                        for x in dom if x == 1 % n))


def crtPiIso(ms: Sequence[int]) -> FinPiRingIso:
    """``crtPiIso hp hpos``: Theorem 4 as one ring isomorphism ``ℤ/M ≅ ∏ ℤ/mᵢ``.

    Needs pairwise coprime, positive moduli. ``toFun x = (x % mᵢ)ᵢ`` and
    ``invFun`` is ``crtList``.

    >>> crtPiIso([3, 4, 5]).invFun((1, 2, 3))
    58
    """
    ms = list(ms)
    assert all(m > 0 for m in ms)
    assert all(coprime(ms[i], ms[j])
               for i in range(len(ms)) for j in range(i + 1, len(ms)))
    return FinPiRingIso(prod(ms), ms,
                        lambda x: tuple(x % m for m in ms),
                        lambda f: crtList(ms, list(f)))


# ---------------------------------------------------------------------------
# Units and Euler's totient
# ---------------------------------------------------------------------------


def totient(n: int) -> int:
    """``totient n = φ(n)``: how many ``k < n`` are coprime to ``n``.

    Note ``totient 1 = 1`` (``k = 0`` is coprime to 1).

    >>> [totient(n) for n in (1, 2, 5, 10, 30)]
    [1, 1, 4, 4, 8]
    """
    return sumTo(lambda k: 1 if coprime(k, n) else 0, n)


def UnitsMod(n: int) -> list[int]:
    """``UnitsMod n``: the units of ℤ/n, the ``x < n`` with ``gcd(x, n) = 1``.

    In Lean it is a type (a subtype of ``Fin n``); here it is the list of its
    elements.

    >>> UnitsMod(10)
    [1, 3, 7, 9]
    """
    return [x for x in range(n) if coprime(x, n)]


def UnitsMod_mul(n: int, x: int, y: int) -> int:
    """``UnitsMod.mul x y``: the product of two units of ℤ/n, ``(x y) % n``.

    >>> UnitsMod_mul(10, 3, 7)
    1
    """
    return nmod(x * y, n)


class FinUnitsIso:
    """``FinUnitsIso n a b``: a group isomorphism ``(ℤ/n)× ≅ (ℤ/a)× × (ℤ/b)×``.

    ``laws()`` checks inverse, multiplication and 1 on every unit.

    >>> iso = crtUnitsIso(2, 5)
    >>> iso.toFun(3), iso.toFun(7), iso.laws()
    ((1, 3), (1, 2), True)
    """

    def __init__(self, n, a, b, toFun, invFun):
        self.n, self.a, self.b = n, a, b
        self.toFun, self.invFun = toFun, invFun

    def laws(self) -> bool:
        n, a, b, f, h = self.n, self.a, self.b, self.toFun, self.invFun
        dom = UnitsMod(n)
        cod = list(cartesian(UnitsMod(a), UnitsMod(b)))
        return (all(f(x) in cod for x in dom)
                and all(h(p) in dom for p in cod)
                and all(h(f(x)) == x for x in dom)
                and all(f(h(p)) == p for p in cod)
                and all(f(UnitsMod_mul(n, x, y))
                        == (UnitsMod_mul(a, f(x)[0], f(y)[0]),
                            UnitsMod_mul(b, f(x)[1], f(y)[1]))
                        for x in dom for y in dom)
                and all(f(x) == (1 % a, 1 % b) for x in dom if x == 1 % n))


def crtUnitsIso(a: int, b: int) -> FinUnitsIso:
    """``crtUnitsIso h ha hb``: ``crtIso`` restricted to the units.

    Needs coprime ``a, b > 0``.

    >>> crtUnitsIso(3, 4).invFun((2, 3))
    11
    """
    iso = crtIso(a, b)
    return FinUnitsIso(a * b, a, b, iso.toFun, iso.invFun)


# ---------------------------------------------------------------------------
# CRT for n moduli that are not coprime
# ---------------------------------------------------------------------------


def lcmL(s: Sequence[tuple[int, int]]) -> int:
    """``lcmL s``: the lcm of the moduli of a system ``s = [(m₁, r₁), …]``.

    >>> lcmL([(4, 1), (6, 3), (10, 5)]), lcmL([])
    (60, 1)
    """
    out = 1
    for m, _ in reversed(list(s)):
        out = lcm(m, out)
    return out


def Solves(x: int, s: Sequence[tuple[int, int]]) -> bool:
    """``Solves x s``: ``x % mᵢ = rᵢ % mᵢ`` for every congruence ``(mᵢ, rᵢ)``.

    >>> Solves(45, [(4, 1), (6, 3), (10, 5)]), Solves(44, [(4, 1)])
    (True, False)
    """
    return all(nmod(x, m) == nmod(r, m) for m, r in s)


def Compatible(s: Sequence[tuple[int, int]]) -> bool:
    """``Compatible s``: every two congruences agree modulo the gcd of their moduli.

    >>> Compatible([(4, 1), (6, 3), (10, 5)]), Compatible([(4, 1), (6, 2)])
    (True, False)
    """
    return all(nmod(r, gcd(m, m2)) == nmod(r2, gcd(m, m2))
               for m, r in s for m2, r2 in s)


# ---------------------------------------------------------------------------
# Families m : Fin k → ℕ
# ---------------------------------------------------------------------------


def prodFin(m: Sequence[int]) -> int:
    """``prodFin m = ∏ i, m i`` for a family ``m : Fin k → ℕ``.

    A family indexed by ``Fin k`` is given as a sequence of length ``k``.

    >>> prodFin([2, 3, 5])
    30
    """
    return prod(list(m))


# ---------------------------------------------------------------------------
# Lean name → Python object (used by verify_all.py --coverage)
# ---------------------------------------------------------------------------

LEAN_DEFINITIONS = {
    "shrink": shrink, "unpair25": unpair25, "prod": prod, "xgcd": xgcd,
    "crt": crt, "crtList": crtList, "pair": pair, "addP": addP, "mulP": mulP,
    "idemCheck": idemCheck, "tupleCount": tupleCount, "fact": fact,
    "oddProd": oddProd, "g": g, "modInv": modInv, "gMod": gMod,
    "sumTo": sumTo, "prodTo": prodTo, "Prime": Prime, "v": v,
    "OddPrime": OddPrime, "oddLcm": oddLcm, "N": N, "e": e, "R": R, "c": c,
    "Sfac": Sfac, "oddPrimeCount": oddPrimeCount,
    "primeCountR": primeCountR, "primeCountRPow": primeCountRPow,
    "waitingCount": waitingCount,
    "FinRingIso": FinRingIso, "crtIso": crtIso,
    "pairList": pairList, "addL": addL, "mulL": mulL,
    "FinPiRingIso": FinPiRingIso, "crtPiIso": crtPiIso, "totient": totient,
    "lcmL": lcmL, "Solves": Solves, "Compatible": Compatible,
    "UnitsMod": UnitsMod, "UnitsMod.mul": UnitsMod_mul,
    "FinUnitsIso": FinUnitsIso, "crtUnitsIso": crtUnitsIso, "prodFin": prodFin,
}
