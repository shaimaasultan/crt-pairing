"""Checks for the Mathlib contribution ``Mathlib/NumberTheory/OddProductLcm.lean``.

The contribution (prepared in ``contrib/``, not yet submitted) states
Theorems 5–9 of the paper with Mathlib's own definitions: the product of the
odd numbers up to ``x`` is their lcm times ``Nat.oddProdLcmRatio x``, whose
``p``-exponent is ``Nat.oddProdLcmExp p x``; the ratio changes exactly at the
odd composites; an odd prime ``p`` divides it exactly when ``3p ≤ x``; and
from ``x = 3`` on some odd prime is always waiting.

Each check computes both sides from the Mathlib meaning (``mathlib_terms``:
``Nat.factorization``, ``Nat.log``, ``Nat.primeFactors``, the double factorial),
independently of ``crt_defs``. They are registered as ``Nat.<name>``, after the
contribution's namespace. Private lemmas are checked too.

30 theorems. Run them with ``python verify_all.py --module mathlib_contrib_checks``.
"""

from __future__ import annotations

import random

from lean_semantics import tsub
from mathlib_terms import (double_factorial, factorial, factorization, finset_lcm,
                           lcm_filter_odd, nat_log, nat_prime, odd_primes_upto,
                           oddProdLcmExp, oddProdLcmRatio, prime_factors,
                           prod_filter_odd)
from registry import ensure, theorem

SEC_FACT = "Mathlib contribution: factorizations"
SEC_JUMP = "Mathlib contribution: the jump rule"
SEC_PRIMES = "Mathlib contribution: where primes enter"
SEC_HIGH = "Mathlib contribution: higher powers"
BOUND = 90


def _odd_primes(n: int) -> list:
    return [p for p in range(3, n + 1, 2) if nat_prime(p)]


# ---------------------------------------------------------------------------
# Factorizations of the odd product and of the lcm (Theorem 5)
# ---------------------------------------------------------------------------


@theorem("Nat.prod_filter_odd_mul_two_pow_mul_factorial", SEC_FACT)
def check_prod_filter_odd_mul_two_pow_mul_factorial(bound: int = 150) -> int:
    """``prod_filter_odd_mul_two_pow_mul_factorial``:
    ``(∏ odd k ≤ x) · (2 ^ (x / 2) · (x / 2)!) = x!``.

    >>> prod_filter_odd(9) * (2 ** 4 * factorial(4)) == factorial(9)
    True
    """
    for x in range(bound):
        ensure(prod_filter_odd(x) * (2 ** (x // 2) * factorial(x // 2)) == factorial(x), x)
    return bound


@theorem("Nat.prod_filter_odd_ne_zero", SEC_FACT)
def check_prod_filter_odd_ne_zero(bound: int = 200) -> int:
    """``prod_filter_odd_ne_zero`` (private): ``∏ odd k ≤ x ≠ 0``.

    >>> prod_filter_odd(0)
    1
    """
    for x in range(bound):
        ensure(prod_filter_odd(x) != 0, x)
    return bound


@theorem("Nat.log_lt_succ", SEC_FACT)
def check_log_lt_succ(bound: int = 120) -> int:
    """``log_lt_succ`` (private): ``Nat.log p x < x + 1``.

    >>> nat_log(2, 100)
    6
    """
    count = 0
    for p in range(0, 20):
        for x in range(bound):
            ensure(nat_log(p, x) < x + 1, p, x)
            count += 1
    return count


@theorem("Nat.factorization_prod_filter_odd", SEC_FACT)
def check_factorization_prod_filter_odd(bound: int = BOUND) -> int:
    """``factorization_prod_filter_odd``: for an odd prime ``p``, the exponent of
    ``p`` in the odd product is ``∑ i ∈ Ico 1 (x + 1), (x / pⁱ + 1) / 2``, the
    odd multiples of ``p``, ``p²``, … up to ``x``.

    >>> factorization(prod_filter_odd(27), 3), sum((27 // 3 ** i + 1) // 2 for i in range(1, 28))
    (8, 8)
    """
    count = 0
    for x in range(bound):
        n = prod_filter_odd(x)
        for p in _odd_primes(bound):
            ensure(factorization(n, p)
                   == sum((x // p ** i + 1) // 2 for i in range(1, x + 1)), p, x)
            count += 1
    return count


@theorem("Nat.lcm_ne_zero_and_factorization_le", SEC_FACT)
def check_lcm_ne_zero_and_factorization_le(n_cases: int = 1500) -> int:
    """``lcm_ne_zero_and_factorization_le`` (private): if every ``k ∈ s`` is
    nonzero with ``p``-exponent ``≤ B``, then ``s.lcm id ≠ 0`` and its
    ``p``-exponent is ``≤ B``.

    >>> factorization(finset_lcm([12, 18, 8]), 2)
    3
    """
    rng = random.Random(21)
    count = 0
    for _ in range(n_cases):
        s = {rng.randint(1, 200) for _ in range(rng.randint(0, 5))}
        p = rng.choice([2, 3, 5, 7, 4, 9])
        B = max((factorization(k, p) for k in s), default=0) + rng.randint(0, 2)
        L = finset_lcm(s)
        ensure(L != 0 and factorization(L, p) <= B, s, p, B)
        count += 1
    return count


@theorem("Nat.lcm_filter_odd_ne_zero", SEC_FACT)
def check_lcm_filter_odd_ne_zero(bound: int = 200) -> int:
    """``lcm_filter_odd_ne_zero`` (private): the lcm of the odd numbers ``≤ x``
    is not 0.

    >>> lcm_filter_odd(0)
    1
    """
    for x in range(bound):
        ensure(lcm_filter_odd(x) != 0, x)
    return bound


@theorem("Nat.factorization_lcm_filter_odd", SEC_FACT)
def check_factorization_lcm_filter_odd(bound: int = 150) -> int:
    """``factorization_lcm_filter_odd``: for an odd prime ``p``, the exponent of
    ``p`` in the lcm of the odd numbers ``≤ x`` is ``Nat.log p x``.

    >>> factorization(lcm_filter_odd(27), 3), nat_log(3, 27)
    (3, 3)
    """
    count = 0
    for x in range(bound):
        L = lcm_filter_odd(x)
        for p in _odd_primes(bound):
            ensure(factorization(L, p) == nat_log(p, x), p, x)
            count += 1
    return count


@theorem("Nat.sum_div_pow_add_one_div_two", SEC_FACT)
def check_sum_div_pow_add_one_div_two(bound: int = 120) -> int:
    """``sum_div_pow_add_one_div_two``: for ``p > 1``,
    ``∑ i ∈ Ico 1 (x + 1), (x / pⁱ + 1) / 2 = Nat.log p x + oddProdLcmExp p x``:
    the odd product's exponent splits into the lcm's and the ratio's.

    >>> nat_log(3, 27) + oddProdLcmExp(3, 27)
    8
    """
    count = 0
    for p in range(2, 30):
        for x in range(bound):
            ensure(sum((x // p ** i + 1) // 2 for i in range(1, x + 1))
                   == nat_log(p, x) + oddProdLcmExp(p, x), p, x)
            count += 1
    return count


@theorem("Nat.oddProdLcmExp_eq_zero_of_lt", SEC_FACT)
def check_oddProdLcmExp_eq_zero_of_lt(bound: int = 80) -> int:
    """``oddProdLcmExp_eq_zero_of_lt``: ``x < p → oddProdLcmExp p x = 0``.

    >>> oddProdLcmExp(11, 10)
    0
    """
    count = 0
    for p in range(bound):
        for x in range(p):
            ensure(oddProdLcmExp(p, x) == 0, p, x)
            count += 1
    return count


@theorem("Nat.factorization_oddProdLcmRatio", SEC_FACT)
def check_factorization_oddProdLcmRatio(bound: int = BOUND) -> int:
    """``factorization_oddProdLcmRatio``: the exponent of ``p`` in
    ``oddProdLcmRatio x`` is ``oddProdLcmExp p x`` for odd primes, else 0.

    >>> factorization(oddProdLcmRatio(27), 3), factorization(oddProdLcmRatio(27), 2)
    (5, 0)
    """
    count = 0
    for x in range(bound):
        r = oddProdLcmRatio(x)
        for p in range(0, bound + 3):
            want = oddProdLcmExp(p, x) if nat_prime(p) and p % 2 == 1 else 0
            ensure(factorization(r, p) == want, x, p)
            count += 1
    return count


@theorem("Nat.oddProdLcmRatio_ne_zero", SEC_FACT)
def check_oddProdLcmRatio_ne_zero(bound: int = 150) -> int:
    """``oddProdLcmRatio_ne_zero``: ``oddProdLcmRatio x ≠ 0``.

    >>> oddProdLcmRatio(0)
    1
    """
    for x in range(bound):
        ensure(oddProdLcmRatio(x) != 0, x)
    return bound


@theorem("Nat.prod_filter_odd_eq_lcm_mul_oddProdLcmRatio", SEC_FACT)
def check_prod_filter_odd_eq_lcm_mul_oddProdLcmRatio(bound: int = 150) -> int:
    """``prod_filter_odd_eq_lcm_mul_oddProdLcmRatio`` (**Theorem 5**): the
    product of the odd numbers ``≤ x`` is their lcm times ``oddProdLcmRatio x``.

    >>> prod_filter_odd(15), lcm_filter_odd(15), oddProdLcmRatio(15)
    (2027025, 45045, 45)
    """
    for x in range(bound):
        ensure(prod_filter_odd(x) == lcm_filter_odd(x) * oddProdLcmRatio(x), x)
    return bound


@theorem("Nat.prod_filter_odd_range_eq_doubleFactorial", SEC_FACT)
def check_prod_filter_odd_range_eq_doubleFactorial(bound: int = 100) -> int:
    """``prod_filter_odd_range_eq_doubleFactorial``:
    ``∏ k ∈ (range (2n + 2)).filter Odd, k = (2n + 1)‼``.

    >>> prod_filter_odd(9), double_factorial(9)
    (945, 945)
    """
    for n in range(bound):
        ensure(prod_filter_odd(2 * n + 1) == double_factorial(2 * n + 1), n)
    return bound


@theorem("Nat.doubleFactorial_eq_lcm_mul_oddProdLcmRatio", SEC_FACT)
def check_doubleFactorial_eq_lcm_mul_oddProdLcmRatio(bound: int = 75) -> int:
    """``doubleFactorial_eq_lcm_mul_oddProdLcmRatio``:
    ``(2n + 1)‼ = lcm(odd numbers ≤ 2n + 1) · oddProdLcmRatio (2n + 1)``.

    >>> double_factorial(21) == lcm_filter_odd(21) * oddProdLcmRatio(21)
    True
    """
    for n in range(bound):
        x = 2 * n + 1
        ensure(double_factorial(x) == finset_lcm(range(1, x + 1, 2)) * oddProdLcmRatio(x), n)
    return bound


@theorem("Nat.oddProdLcmExp_eq_sum_Ico", SEC_FACT)
def check_oddProdLcmExp_eq_sum_Ico(bound: int = 100) -> int:
    """``oddProdLcmExp_eq_sum_Ico`` (private): for ``p > 1`` the sum may run one
    step further: ``oddProdLcmExp p x = ∑ i ∈ Ico 1 (x + 2), …``.

    >>> oddProdLcmExp(3, 27)
    5
    """
    count = 0
    for p in range(2, 25):
        for x in range(bound):
            ensure(oddProdLcmExp(p, x)
                   == sum(tsub((x // p ** i + 1) // 2, 1) for i in range(1, x + 2)), p, x)
            count += 1
    return count


# ---------------------------------------------------------------------------
# The jump rule (Theorem 6)
# ---------------------------------------------------------------------------


@theorem("Nat.div_add_one_div_two_sub_one_ne_iff", SEC_JUMP)
def check_div_add_one_div_two_sub_one_ne_iff(bound: int = 200) -> int:
    """``div_add_one_div_two_sub_one_ne_iff`` (private): for odd ``q``, the term
    ``(x / q + 1) / 2 - 1`` changes from ``x`` to ``x + 1`` exactly when
    ``q ∣ x + 1``, ``x + 1`` is odd and ``q < x + 1``.

    >>> [x + 1 for x in range(30) if ((x + 1) // 5 + 1) // 2 - 1 != (x // 5 + 1) // 2 - 1 and x > 5]
    [15, 25]
    """
    count = 0
    for q in range(1, 40, 2):
        for x in range(bound):
            lhs = tsub(((x + 1) // q + 1) // 2, 1) != tsub((x // q + 1) // 2, 1)
            rhs = (x + 1) % q == 0 and (x + 1) % 2 == 1 and q < x + 1
            ensure(lhs == rhs, q, x)
            count += 1
    return count


@theorem("Nat.oddProdLcmRatio_eq_iff", SEC_JUMP)
def check_oddProdLcmRatio_eq_iff(bound: int = 45) -> int:
    """``oddProdLcmRatio_eq_iff``: two ratios are equal iff their exponents agree
    at every odd prime.

    >>> oddProdLcmRatio(15) == oddProdLcmRatio(19)
    True
    """
    count = 0
    exps = {x: {p: oddProdLcmExp(p, x) for p in _odd_primes(bound)} for x in range(bound)}
    vals = {x: oddProdLcmRatio(x) for x in range(bound)}
    for x in range(bound):
        for y in range(bound):
            ensure((vals[x] == vals[y]) == (exps[x] == exps[y]), x, y)
            count += 1
    return count


@theorem("Nat.oddProdLcmRatio_succ_ne_iff", SEC_JUMP)
def check_oddProdLcmRatio_succ_ne_iff(bound: int = 150) -> int:
    """``oddProdLcmRatio_succ_ne_iff`` (**Theorem 6**): the ratio changes from
    ``x`` to ``x + 1`` exactly when ``x + 1`` is an odd composite.

    >>> [x + 1 for x in range(30) if oddProdLcmRatio(x + 1) != oddProdLcmRatio(x)]
    [9, 15, 21, 25, 27]
    """
    prev = oddProdLcmRatio(0)
    for x in range(bound):
        m = x + 1
        cur = oddProdLcmRatio(m)
        ensure((cur != prev) == (m % 2 == 1 and m > 1 and not nat_prime(m)), x)
        prev = cur
    return bound


# ---------------------------------------------------------------------------
# Where primes enter (Theorems 7, 8 and 9)
# ---------------------------------------------------------------------------


@theorem("Nat.Prime.dvd_oddProdLcmRatio_iff", SEC_PRIMES)
def check_prime_dvd_oddProdLcmRatio_iff(bound: int = 130) -> int:
    """``Nat.Prime.dvd_oddProdLcmRatio_iff`` (**Theorem 7**): for an odd prime
    ``p``, ``p ∣ oddProdLcmRatio x ↔ 3p ≤ x``.

    >>> [x for x in range(40) if oddProdLcmRatio(x) % 7 == 0][:1]
    [21]
    """
    count = 0
    for x in range(bound):
        r = oddProdLcmRatio(x)
        for p in _odd_primes(bound):
            ensure((r % p == 0) == (3 * p <= x), p, x)
            count += 1
    return count


@theorem("Nat.not_two_dvd_oddProdLcmRatio", SEC_PRIMES)
def check_not_two_dvd_oddProdLcmRatio(bound: int = 150) -> int:
    """``not_two_dvd_oddProdLcmRatio``: the ratio is odd.

    >>> oddProdLcmRatio(27) % 2
    1
    """
    for x in range(bound):
        ensure(oddProdLcmRatio(x) % 2 == 1, x)
    return bound


@theorem("Nat.primeFactors_oddProdLcmRatio", SEC_PRIMES)
def check_primeFactors_oddProdLcmRatio(bound: int = 110) -> int:
    """``primeFactors_oddProdLcmRatio`` (**Theorem 8**): the primes dividing the
    ratio are exactly the odd primes ``≤ x / 3``.

    >>> sorted(prime_factors(oddProdLcmRatio(40)))
    [3, 5, 7, 11, 13]
    """
    for x in range(bound):
        ensure(prime_factors(oddProdLcmRatio(x)) == set(odd_primes_upto(x // 3)), x)
    return bound


@theorem("Nat.primeFactors_oddProdLcmRatio_three_mul", SEC_PRIMES)
def check_primeFactors_oddProdLcmRatio_three_mul(bound: int = 40) -> int:
    """``primeFactors_oddProdLcmRatio_three_mul``: at ``3q`` exactly the prime
    ``q`` joins the prime factors.

    >>> sorted(prime_factors(oddProdLcmRatio(33)) - prime_factors(oddProdLcmRatio(32)))
    [11]
    """
    for q in _odd_primes(bound):
        ensure(prime_factors(oddProdLcmRatio(3 * q))
               == prime_factors(oddProdLcmRatio(3 * q - 1)) | {q}, q)
        ensure(q not in prime_factors(oddProdLcmRatio(3 * q - 1)), q)
    return len(_odd_primes(bound))


@theorem("Nat.card_filter_prime_odd_eq", SEC_PRIMES)
def check_card_filter_prime_odd_eq(bound: int = 110) -> int:
    """``card_filter_prime_odd_eq`` (**Theorem 9**, the gap): the odd primes
    ``≤ x`` are those dividing the ratio plus those in ``(x / 3, x]``.

    >>> len(odd_primes_upto(100)), len(prime_factors(oddProdLcmRatio(100))), len([p for p in odd_primes_upto(100) if p > 33])
    (24, 10, 14)
    """
    for x in range(bound):
        waiting = [p for p in odd_primes_upto(x) if x // 3 < p]
        ensure(len(odd_primes_upto(x))
               == len(prime_factors(oddProdLcmRatio(x))) + len(waiting), x)
    return bound


@theorem("Nat.exists_prime_odd_div_three_lt_le", SEC_PRIMES)
def check_exists_prime_odd_div_three_lt_le(bound: int = 6000) -> int:
    """``exists_prime_odd_div_three_lt_le``: for ``x ≥ 3`` there is an odd prime
    ``p`` with ``x / 3 < p ≤ x`` (from Bertrand's postulate).

    >>> next(p for p in range(10 // 3 + 1, 11) if nat_prime(p) and p % 2)
    5
    """
    primes = _odd_primes(bound)
    i = 0
    for x in range(3, bound):
        while primes[i] <= x // 3:
            i += 1
        ensure(primes[i] <= x, x)
    return bound - 3


@theorem("Nat.card_primeFactors_oddProdLcmRatio_lt", SEC_PRIMES)
def check_card_primeFactors_oddProdLcmRatio_lt(bound: int = 110) -> int:
    """``card_primeFactors_oddProdLcmRatio_lt``: from ``x = 3`` on, the ratio has
    fewer prime factors than there are odd primes ``≤ x``.

    >>> len(prime_factors(oddProdLcmRatio(9))), len(odd_primes_upto(9))
    (1, 3)
    """
    for x in range(3, bound):
        ensure(len(prime_factors(oddProdLcmRatio(x))) < len(odd_primes_upto(x)), x)
    return bound - 3


# ---------------------------------------------------------------------------
# Higher powers of a prime in the ratio (Theorem 10 and Corollary D1)
# ---------------------------------------------------------------------------


@theorem("Nat.Prime.factorization_oddProdLcmRatio_of_lt", SEC_HIGH)
def check_factorization_oddProdLcmRatio_of_lt(bound: int = 130) -> int:
    """``Nat.Prime.factorization_oddProdLcmRatio_of_lt``: for an odd prime ``p``
    and ``x < 3p²``, the exponent of ``p`` in the ratio is ``(x / p + 1) / 2 - 1``.

    >>> factorization(oddProdLcmRatio(26), 3), (26 // 3 + 1) // 2 - 1
    (3, 3)
    """
    count = 0
    for x in range(bound):
        r = oddProdLcmRatio(x)
        for p in _odd_primes(bound):
            if x < 3 * p * p:
                ensure(factorization(r, p) == tsub((x // p + 1) // 2, 1), p, x)
                count += 1
    return count


@theorem("Nat.Prime.div_add_one_div_two_sub_one_le_factorization_oddProdLcmRatio", SEC_HIGH)
def check_div_add_one_div_two_sub_one_le_factorization(bound: int = 130) -> int:
    """``Nat.Prime.div_add_one_div_two_sub_one_le_factorization_oddProdLcmRatio``:
    the exponent of an odd prime ``p`` is always at least ``(x / p + 1) / 2 - 1``;
    at ``27 = 3³`` it is larger.

    >>> factorization(oddProdLcmRatio(27), 3), (27 // 3 + 1) // 2 - 1
    (5, 4)
    """
    count = 0
    for x in range(bound):
        r = oddProdLcmRatio(x)
        for p in _odd_primes(bound):
            ensure(tsub((x // p + 1) // 2, 1) <= factorization(r, p), p, x)
            count += 1
    return count


@theorem("Nat.Prime.pow_dvd_oddProdLcmRatio_iff", SEC_HIGH)
def check_pow_dvd_oddProdLcmRatio_iff(bound: int = 130) -> int:
    """``Nat.Prime.pow_dvd_oddProdLcmRatio_iff`` (**Theorem 10**): for an odd prime
    ``p``, ``j ≠ 0`` and ``2j + 1 ≤ 3p``, ``p^j ∣ oddProdLcmRatio x ↔ (2j + 1)p ≤ x``.

    >>> [x for x in range(60) if oddProdLcmRatio(x) % 25 == 0][:1]
    [25]
    """
    count = 0
    for x in range(bound):
        r = oddProdLcmRatio(x)
        for p in _odd_primes(bound):
            for j in range(1, 9):
                if 2 * j + 1 <= 3 * p:
                    ensure((r % p ** j == 0) == ((2 * j + 1) * p <= x), p, j, x)
                    count += 1
    return count


@theorem("Nat.Prime.factorization_oddProdLcmRatio_eq", SEC_HIGH)
def check_factorization_oddProdLcmRatio_eq(bound: int = 200) -> int:
    """``Nat.Prime.factorization_oddProdLcmRatio_eq`` (**Corollary D1**): with
    ``2j + 3 ≤ 3p``, the exponent of ``p`` is ``j`` for
    ``(2j + 1)p ≤ x < (2j + 3)p``; ``j = 0`` included (``p ≤ x < 3p``).

    >>> [factorization(oddProdLcmRatio(x), 7) for x in (7, 20, 21, 34, 35)]
    [0, 0, 1, 1, 2]
    """
    count = 0
    ratios = {}
    for p in _odd_primes(bound):
        j = 0
        while 2 * j + 3 <= 3 * p and (2 * j + 1) * p < bound:
            for x in range((2 * j + 1) * p, min((2 * j + 3) * p, bound)):
                if x not in ratios:
                    ratios[x] = oddProdLcmRatio(x)
                ensure(factorization(ratios[x], p) == j, p, j, x)
                count += 1
            j += 1
    return count


@theorem("Nat.filter_prime_odd_pow_dvd_oddProdLcmRatio", SEC_HIGH)
def check_filter_prime_odd_pow_dvd_oddProdLcmRatio(bound: int = 130) -> int:
    """``filter_prime_odd_pow_dvd_oddProdLcmRatio``: for ``1 ≤ j ≤ 4`` the odd
    primes whose ``j``-th power divides the ratio are the odd primes
    ``≤ x / (2j + 1)``: the staircases at ``3P``, ``5P``, ``7P``, ``9P``.

    >>> [p for p in odd_primes_upto(100) if oddProdLcmRatio(100) % p ** 2 == 0]
    [3, 5, 7, 11, 13, 17, 19]
    """
    count = 0
    for x in range(bound):
        r = oddProdLcmRatio(x)
        for j in range(1, 5):
            lhs = [p for p in odd_primes_upto(x) if r % p ** j == 0]
            ensure(lhs == odd_primes_upto(x // (2 * j + 1)), x, j)
            count += 1
    return count
