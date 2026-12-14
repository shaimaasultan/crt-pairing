"""Checks for CRT.lean §13: the odd product ``g(x) = 1 · 3 · 5 ⋯`` and
computing it in ℤ/n.

14 theorems. Run them with ``python verify_all.py --module thm_c_odd_product``.
"""

from __future__ import annotations

from crt_defs import crt, fact, g, gMod, modInv, oddProd
from lean_semantics import coprime
from registry import ensure, theorem


@theorem("fact_pos", "§13 g(x)")
def check_fact_pos(bound: int = 200) -> int:
    """``fact_pos n``: ``0 < n!``.

    >>> fact(0), fact(6)
    (1, 720)
    """
    for n in range(bound):
        ensure(fact(n) > 0, n)
    return bound


@theorem("fact_odd_split", "§13 g(x)")
def check_fact_odd_split(bound: int = 120) -> int:
    """``fact_odd_split k``: ``(2k+1)! = 2ᵏ · k! · g(2k+1)``.

    The even factors ``2·4⋯2k = 2ᵏ k!`` and the odd ones give ``g``.

    >>> fact(7), 2 ** 3 * fact(3) * g(7)
    (5040, 5040)
    """
    for k in range(bound):
        ensure(fact(2 * k + 1) == 2 ** k * fact(k) * g(2 * k + 1), k)
    return bound


@theorem("fact_even_split", "§13 g(x)")
def check_fact_even_split(bound: int = 120) -> int:
    """``fact_even_split k``: ``(2k)! = 2ᵏ · k! · g(2k)``.

    >>> fact(8), 2 ** 4 * fact(4) * g(8)
    (40320, 40320)
    """
    for k in range(bound):
        ensure(fact(2 * k) == 2 ** k * fact(k) * g(2 * k), k)
    return bound


@theorem("fact_split", "§13 g(x)")
def check_fact_split(bound: int = 240) -> int:
    """``fact_split x``: ``x! = 2^⌊x/2⌋ · ⌊x/2⌋! · g(x)``.

    >>> fact(10) == 2 ** 5 * fact(5) * g(10)
    True
    """
    for x in range(bound):
        ensure(fact(x) == 2 ** (x // 2) * fact(x // 2) * g(x), x)
    return bound


@theorem("g_odd_formula", "§13 g(x)")
def check_g_odd_formula(bound: int = 120) -> int:
    """``g_odd_formula k``: ``g(2k+1) = (2k+1)! / (2ᵏ k!)``.

    >>> fact(7) // (2 ** 3 * fact(3))
    105
    """
    for k in range(bound):
        ensure(g(2 * k + 1) == fact(2 * k + 1) // (2 ** k * fact(k)), k)
    return bound


@theorem("g_even_formula", "§13 g(x)")
def check_g_even_formula(bound: int = 120) -> int:
    """``g_even_formula k``: ``g(2k) = (2k)! / (2ᵏ k!)``.

    >>> fact(10) // (2 ** 5 * fact(5))
    945
    """
    for k in range(bound):
        ensure(g(2 * k) == fact(2 * k) // (2 ** k * fact(k)), k)
    return bound


@theorem("odd_dvd_oddProd", "§13 g(x)")
def check_odd_dvd_oddProd(bound: int = 80) -> int:
    """``odd_dvd_oddProd``: for ``j ≤ k``, ``2j + 1`` divides ``oddProd k``.

    >>> oddProd(3) % 7, oddProd(3) % 5
    (0, 0)
    """
    n_cases = 0
    for k in range(bound):
        P = oddProd(k)
        for j in range(k + 1):
            ensure(P % (2 * j + 1) == 0, j, k)
            n_cases += 1
    return n_cases


@theorem("odd_dvd_g", "§13 g(x)")
def check_odd_dvd_g(bound: int = 120) -> int:
    """``odd_dvd_g``: every odd ``m ≤ x`` divides ``g(x)``.

    >>> g(10) % 9, g(10) % 7
    (0, 0)
    """
    n_cases = 0
    for x in range(bound):
        gx = g(x)
        for m in range(1, x + 1, 2):
            ensure(gx % m == 0, m, x)
            n_cases += 1
    return n_cases


@theorem("g_mod_odd", "§13 g(x)")
def check_g_mod_odd(bound: int = 120) -> int:
    """``g_mod_odd``: ``g(x) % m = 0`` for odd ``m ≤ x`` (the same fact as a
    remainder).

    >>> g(15) % 15
    0
    """
    return check_odd_dvd_g(bound)


@theorem("modInv_spec", "§13 g(x)")
def check_modInv_spec(bound: int = 120) -> int:
    """``modInv_spec``: for ``gcd(a, n) = 1`` and ``n > 0``,
    ``a · modInv a n ≡ 1 (mod n)``.

    Checked for all ``a < bound``, ``1 ≤ n < bound``.

    >>> modInv(7, 12), 7 * modInv(7, 12) % 12
    (7, 1)
    """
    n_cases = 0
    for a in range(bound):
        for n in range(1, bound):
            if coprime(a, n):
                ensure(a * modInv(a, n) % n == 1 % n, a, n)
                n_cases += 1
    return n_cases


@theorem("gMod_spec", "§13 g(x)")
def check_gMod_spec(bound: int = 60) -> int:
    """``gMod_spec``: if ``2^⌊x/2⌋ ⌊x/2⌋!`` is coprime to ``n > 0``, then
    ``gMod x n = g(x) % n``.

    Checked for all ``x < bound``, ``1 ≤ n < 4 bound`` meeting the hypothesis.

    >>> gMod(10, 13), g(10) % 13
    (9, 9)
    """
    n_cases = 0
    for x in range(bound):
        even = 2 ** (x // 2) * fact(x // 2)
        gx = g(x)
        for n in range(1, 4 * bound):
            if coprime(even, n):
                ensure(gMod(x, n) == gx % n, x, n)
                n_cases += 1
    return n_cases


@theorem("mod_eq_crt", "§13 g(x)")
def check_mod_eq_crt(bound: int = 14) -> int:
    """``mod_eq_crt``: for coprime ``a, b > 0``,
    ``x % (a b) = crt a b (x % a) (x % b)``.

    >>> 2688 % 10, crt(2, 5, 2688 % 2, 2688 % 5)
    (8, 8)
    """
    n_cases = 0
    for a in range(1, bound):
        for b in range(1, bound):
            if not coprime(a, b):
                continue
            for x in range(0, 4 * a * b, 1):
                ensure(x % (a * b) == crt(a, b, x % a, x % b), a, b, x)
                n_cases += 1
    return n_cases


@theorem("g_crt", "§13 g(x)")
def check_g_crt(bound: int = 40) -> int:
    """``g_crt``: for coprime ``a, b > 0``,
    ``g(x) % (a b) = crt a b (g(x) % a) (g(x) % b)``: ``g(x)`` mod ``a b`` comes
    from ``g(x)`` mod ``a`` and mod ``b``.

    >>> g(15) % 323, crt(17, 19, g(15) % 17, g(15) % 19)
    (200, 200)
    """
    n_cases = 0
    for x in range(bound):
        gx = g(x)
        for a in range(1, 20):
            for b in range(1, 20):
                if coprime(a, b):
                    ensure(gx % (a * b) == crt(a, b, gx % a, gx % b), x, a, b)
                    n_cases += 1
    return n_cases


@theorem("g_examples", "§13 g(x)")
def check_g_examples() -> int:
    """``g_examples``: ``g 7 = g 8 = 105``, ``g 10 = 945``, ``g 15 = 2027025``,
    the factorial formulas, two ``gMod`` values and one ``crt`` value.

    >>> g(7), g(8), g(10), g(15)
    (105, 105, 945, 2027025)
    """
    ensure(g(7) == 105 and g(8) == 105 and g(10) == 945 and g(15) == 2027025)
    ensure(fact(7) // (2 ** 3 * fact(3)) == 105)
    ensure(fact(10) // (2 ** 5 * fact(5)) == 945)
    ensure(gMod(7, 11) == 105 % 11 and gMod(10, 13) == 945 % 13)
    ensure(crt(17, 19, g(15) % 17, g(15) % 19) == g(15) % 323)
    return 5
