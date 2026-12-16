"""Python versions of the Mathlib notions used by the two other Lean files.

``bridge/MathlibBridge.lean`` proves that the definitions of ``CRT.lean`` agree
with Mathlib's (``Nat.Prime``, ``padicValNat``, ``Nat.totient``,
``Nat.chineseRemainder``, ``ZMod.chineseRemainder``, the double factorial,
``Finset`` sums, products and lcms, …). The Mathlib contribution
``Mathlib/NumberTheory/OddProductLcm.lean`` states Theorems 5–9 with Mathlib's
own definitions (``Nat.factorization``, ``Nat.log``, ``Nat.primeFactors``).

The functions here compute those Mathlib notions directly from their Mathlib
meaning, *without* using ``crt_defs``. So a bridge check compares two
independent computations: the ``CRT.lean`` port in ``crt_defs`` and the
Mathlib meaning here.

Lean's conventions are kept: natural subtraction truncates at 0, ``n / 0 = 0``,
``Nat.log b n = 0`` when ``b ≤ 1`` or ``n < b``, and the factorization of 0 or
at a non-prime is 0.
"""

from __future__ import annotations

from functools import reduce
from math import gcd, lcm, log, prod
from typing import Iterable, Sequence

from lean_semantics import ndiv, tsub


# ---------------------------------------------------------------------------
# Primes, valuations, factorization
# ---------------------------------------------------------------------------


def nat_prime(n: int) -> bool:
    """Mathlib's ``Nat.Prime n``, by trial division.

    >>> [n for n in range(20) if nat_prime(n)]
    [2, 3, 5, 7, 11, 13, 17, 19]
    """
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def padic_val_nat(p: int, m: int) -> int:
    """Mathlib's ``padicValNat p m``: the exponent of the prime ``p`` in ``m``
    (0 when ``m = 0``).

    >>> padic_val_nat(3, 54), padic_val_nat(2, 54), padic_val_nat(5, 0)
    (3, 1, 0)
    """
    if m == 0 or p < 2:
        return 0
    k = 0
    while m % p == 0:
        m //= p
        k += 1
    return k


def multiplicity(p: int, m: int) -> int:
    """Mathlib's ``multiplicity p m`` for ``p > 1`` and ``m > 0``: the largest
    ``k`` with ``pᵏ ∣ m``.

    >>> multiplicity(2, 48), multiplicity(7, 48)
    (4, 0)
    """
    k = 0
    while m % p ** (k + 1) == 0:
        k += 1
    return k


def factorization(n: int, p: int) -> int:
    """Mathlib's ``n.factorization p``: the exponent of ``p`` in ``n`` when
    ``p`` is prime and ``n ≠ 0``, else 0.

    >>> factorization(360, 2), factorization(360, 4), factorization(0, 2)
    (3, 0, 0)
    """
    return padic_val_nat(p, n) if nat_prime(p) else 0


def prime_factors_list(n: int) -> list:
    """Mathlib's ``Nat.primeFactorsList n``: the primes of ``n`` with repeats,
    in increasing order (empty for 0 and 1).

    >>> prime_factors_list(360), prime_factors_list(1), prime_factors_list(0)
    ([2, 2, 2, 3, 3, 5], [], [])
    """
    out, d = [], 2
    if n < 2:
        return out
    while d * d <= n:
        while n % d == 0:
            out.append(d)
            n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


def prime_factors(n: int) -> set:
    """Mathlib's ``n.primeFactors``: the set of primes dividing ``n`` (empty
    for 0 and 1).

    >>> sorted(prime_factors(945))
    [3, 5, 7]
    """
    return set(prime_factors_list(n))


def nat_log(b: int, n: int) -> int:
    """Mathlib's ``Nat.log b n``: the largest ``k`` with ``bᵏ ≤ n``, and 0 when
    ``b ≤ 1`` or ``n < b``.

    >>> nat_log(3, 26), nat_log(3, 27), nat_log(1, 50), nat_log(5, 4)
    (2, 3, 0, 0)
    """
    if b <= 1 or n < b:
        return 0
    k = 0
    while b ** (k + 1) <= n:
        k += 1
    return k


def nat_totient(n: int) -> int:
    """Mathlib's ``Nat.totient n``: the ``k < n`` coprime to ``n``.

    >>> [nat_totient(n) for n in range(8)]
    [0, 1, 1, 2, 2, 4, 2, 6]
    """
    return sum(1 for k in range(n) if gcd(k, n) == 1)


def double_factorial(n: int) -> int:
    """Mathlib's ``n‼ = n · (n - 2) · (n - 4) ⋯``.

    >>> double_factorial(9), double_factorial(8), double_factorial(0)
    (945, 384, 1)
    """
    return prod(range(n, 0, -2))


def factorial(n: int) -> int:
    """``n!``.

    >>> factorial(6)
    720
    """
    return prod(range(1, n + 1))


# ---------------------------------------------------------------------------
# Finset sums, products and lcms over the odd numbers
# ---------------------------------------------------------------------------


def odd_range(x: int) -> list:
    """``(range (x + 1)).filter Odd``: the odd numbers ``≤ x``.

    >>> odd_range(9)
    [1, 3, 5, 7, 9]
    """
    return list(range(1, x + 1, 2))


def finset_lcm(xs: Iterable[int]) -> int:
    """``s.lcm id``: the lcm of a finite set (1 for the empty set).

    >>> finset_lcm([4, 6, 10]), finset_lcm([])
    (60, 1)
    """
    return reduce(lcm, xs, 1)


def prod_filter_odd(x: int) -> int:
    """``∏ k ∈ (range (x + 1)).filter Odd, k``.

    >>> prod_filter_odd(9), prod_filter_odd(10)
    (945, 945)
    """
    return prod(odd_range(x))


def lcm_filter_odd(x: int) -> int:
    """``((range (x + 1)).filter Odd).lcm id``.

    >>> lcm_filter_odd(9)
    315
    """
    return finset_lcm(odd_range(x))


def odd_primes_upto(x: int) -> list:
    """``(range (x + 1)).filter (fun p => p.Prime ∧ Odd p)``.

    >>> odd_primes_upto(13)
    [3, 5, 7, 11, 13]
    """
    return [p for p in range(x + 1) if nat_prime(p) and p % 2 == 1]


# ---------------------------------------------------------------------------
# The ratio, in Mathlib terms
# ---------------------------------------------------------------------------


def bridge_exp(p: int, x: int) -> int:
    """The exponent in the bridge's ``ratio``:
    ``∑ i ∈ range x, ((x / p ^ (i + 1) + 1) / 2 - 1)``.

    >>> bridge_exp(3, 27), bridge_exp(5, 27)
    (5, 2)
    """
    return sum(tsub((ndiv(x, p ** (i + 1)) + 1) // 2, 1) for i in range(x))


def ratio(x: int) -> int:
    """The bridge's ``ratio x``: ``∏ P ^ e_P(x)`` over the odd primes ``P ≤ x``,
    written with Mathlib's primes and ``Finset`` sums only.

    >>> [ratio(x) for x in (8, 9, 15, 21, 27)]
    [1, 3, 45, 945, 42525]
    """
    return prod(p ** bridge_exp(p, x) for p in odd_primes_upto(x))


def oddProdLcmExp(p: int, x: int) -> int:
    """The contribution's ``Nat.oddProdLcmExp p x``:
    ``∑ i ∈ Ico 1 (x + 1), ((x / p ^ i + 1) / 2 - 1)``.

    >>> oddProdLcmExp(3, 27), oddProdLcmExp(7, 27), oddProdLcmExp(11, 27)
    (5, 1, 0)
    """
    return sum(tsub((ndiv(x, p ** i) + 1) // 2, 1) for i in range(1, x + 1))


def oddProdLcmRatio(x: int) -> int:
    """The contribution's ``Nat.oddProdLcmRatio x``:
    ``∏ p ∈ (range (x + 1)).filter (p.Prime ∧ Odd p), p ^ oddProdLcmExp p x``.

    >>> [oddProdLcmRatio(x) for x in (8, 9, 15, 21, 27)]
    [1, 3, 45, 945, 42525]
    """
    return prod(p ** oddProdLcmExp(p, x) for p in odd_primes_upto(x))


# ---------------------------------------------------------------------------
# The Chinese remainder theorem in Mathlib terms
# ---------------------------------------------------------------------------


def mod_eq(a: int, b: int, n: int) -> bool:
    """Mathlib's ``a ≡ b [MOD n]`` (and ``[ZMOD n]`` for integers): equal
    remainders, with Lean's ``% 0`` being the identity.

    >>> mod_eq(17, 2, 5), mod_eq(-3, 2, 5), mod_eq(4, 4, 0), mod_eq(4, 5, 0)
    (True, True, True, False)
    """
    if n == 0:
        return a == b
    return a % abs(n) == b % abs(n)


def chinese_remainder(a: int, b: int, r: int, s: int) -> int:
    """The value of Mathlib's ``Nat.chineseRemainder`` for coprime positive
    ``a, b``: the unique ``k < a b`` with ``k ≡ r [MOD a]`` and ``k ≡ s [MOD b]``.

    >>> chinese_remainder(3, 5, 2, 3)
    8
    """
    return next(k for k in range(a * b) if k % a == r % a and k % b == s % b)


def chinese_remainder_prime(a: int, b: int, r: int, s: int) -> int:
    """The value of Mathlib's ``Nat.chineseRemainder'`` for positive ``a, b``
    and ``r ≡ s [MOD gcd a b]``: the least ``k`` solving both congruences; it
    is below ``lcm a b``.

    >>> chinese_remainder_prime(4, 6, 1, 3)
    9
    """
    return next(k for k in range(lcm(a, b)) if k % a == r % a and k % b == s % b)


def chinese_remainder_of_list(ms: Sequence[int], rs: Sequence[int]) -> int:
    """The value of Mathlib's ``Nat.chineseRemainderOfList`` for pairwise
    coprime positive moduli: the unique solution below the product.

    >>> chinese_remainder_of_list([3, 5, 7], [2, 3, 2])
    23
    """
    return next(k for k in range(prod(ms))
                if all(k % m == r % m for m, r in zip(ms, rs)))


def zmod_is_unit(x: int, n: int) -> bool:
    """``IsUnit (x : ZMod n)``. ``ZMod 0`` is ``ℤ``, whose units are ``±1``.

    >>> [x for x in range(10) if zmod_is_unit(x, 10)], zmod_is_unit(1, 0)
    ([1, 3, 7, 9], True)
    """
    if n == 0:
        return x == 1
    return any((x * y) % n == 1 % n for y in range(n))


def zmod_chinese_remainder(a: int, b: int, x: int) -> tuple:
    """Mathlib's ``ZMod.chineseRemainder`` on ``x : ZMod (a b)``: the pair of
    remainders.

    >>> zmod_chinese_remainder(3, 5, 7)
    (1, 2)
    """
    return x % a, x % b


def zmod_prod_equiv_pi(ms: Sequence[int], x: int) -> tuple:
    """Mathlib's ``ZMod.prodEquivPi`` on ``x``: its remainder modulo every ``mᵢ``.

    >>> zmod_prod_equiv_pi([3, 5, 7], 52)
    (1, 2, 3)
    """
    return tuple(x % m for m in ms)


# ---------------------------------------------------------------------------
# Chebyshev's psi and the lcm (bridge/RatioPsi.lean)

def chebyshev_psi(x: int) -> float:
    """Mathlib's ``Chebyshev.psi x``: the sum of ``log p`` over the prime powers
    ``p^k ≤ x``, computed from its definition.

    >>> round(chebyshev_psi(10), 6) == round(log(2520), 6)
    True
    """
    total = 0.0
    for p in range(2, x + 1):
        if nat_prime(p):
            q = p
            while q <= x:
                total += log(p)
                q *= p
    return total


def lcm_upto(n: int) -> int:
    """Mathlib's ``Nat.lcmUpto n``: the lcm of ``1, …, n``.

    >>> lcm_upto(10)
    2520
    """
    return finset_lcm(range(1, n + 1))


def odd_lcm_m(x: int) -> int:
    """``RatioPsi``'s ``oddLcmM x``: the lcm of the odd numbers ``≤ x``.

    >>> odd_lcm_m(10)
    315
    """
    return finset_lcm(odd_range(x))


def ratio_error(x: int) -> float:
    """``RatioPsi``'s ``ratioError x = log (ratio x) - (log (∏ odd k ≤ x, k) - x)``.

    >>> round(ratio_error(9), 6) == round(log(3) - (log(945) - 9), 6)
    True
    """
    return log(ratio(x)) - (log(prod_filter_odd(x)) - x)


#: The definitions of the bridge and of the Mathlib contribution, by Lean name
#: (``Bridge.`` for ``CRTPairing.Bridge``, ``Nat.`` for the contribution).
MATHLIB_DEFINITIONS = {
    "Bridge.ratio": ratio,
    "Nat.oddProdLcmExp": oddProdLcmExp,
    "Nat.oddProdLcmRatio": oddProdLcmRatio,
    "RatioPsi.oddLcmM": odd_lcm_m,
    "RatioPsi.ratioError": ratio_error,
}


if __name__ == "__main__":
    import doctest
    doctest.testmod()
