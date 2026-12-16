"""Checks for ``bridge/RatioPsi.lean``: the CRT ratio and Chebyshev's ψ.

The file proves ``lcm 1..x = 2^⌊log₂ x⌋ · lcm(odd k ≤ x)`` and, from Mathlib's
``ψ n = log (lcm 1..n)``, the identity

    log (ratio x) = log (∏ odd k ≤ x, k) - ψ x + ⌊log₂ x⌋ · log 2.

So the ratio error ``log (ratio x) - (log (∏ odd k ≤ x, k) - x)`` is ``x - ψ x``
plus a term between 0 and ``log x``, and RH (given von Koch's theorem) is a
growth bound on the CRT ratio.

Each check computes ψ from its definition (``mathlib_terms.chebyshev_psi``) and
the ratio from the bridge's formula, independently of the Lean proof. The
asymptotic theorems are checked through the finite inequalities their proofs
rest on; no finite computation tests RH itself. The checks are registered as
``RatioPsi.<name>``.

12 theorems. Run them with ``python verify_all.py --module ratio_psi_checks``.
"""

from __future__ import annotations

from math import isclose, log, sqrt

from mathlib_terms import (chebyshev_psi, finset_lcm, lcm_upto, nat_log, odd_lcm_m,
                           odd_range, prod_filter_odd, ratio, ratio_error)
from registry import ensure, theorem

SEC = "The CRT ratio and Chebyshev's psi"
TOL = 1e-7


def _close(a: float, b: float) -> bool:
    return isclose(a, b, rel_tol=TOL, abs_tol=TOL)


@theorem("RatioPsi.oddLcmM_dvd_prod", SEC)
def check_oddLcmM_dvd_prod(bound: int = 120) -> int:
    """``oddLcmM_dvd_prod``: the lcm of the odd numbers ``≤ x`` divides their product.

    >>> prod_filter_odd(9) % odd_lcm_m(9)
    0
    """
    for x in range(bound):
        ensure(prod_filter_odd(x) % odd_lcm_m(x) == 0, x)
    return bound


@theorem("RatioPsi.prod_odd_ne_zero", SEC)
def check_prod_odd_ne_zero(bound: int = 120) -> int:
    """``prod_odd_ne_zero``: the product of the odd numbers ``≤ x`` is not 0.

    >>> prod_filter_odd(0), prod_filter_odd(7)
    (1, 105)
    """
    for x in range(bound):
        ensure(prod_filter_odd(x) != 0, x)
    return bound


@theorem("RatioPsi.not_two_dvd_oddLcmM", SEC)
def check_not_two_dvd_oddLcmM(bound: int = 300) -> int:
    """``not_two_dvd_oddLcmM``: the lcm of the odd numbers is odd.

    >>> odd_lcm_m(15) % 2
    1
    """
    for x in range(bound):
        ensure(odd_lcm_m(x) % 2 == 1, x)
    return bound


@theorem("RatioPsi.oddLcmM_ne_zero", SEC)
def check_oddLcmM_ne_zero(bound: int = 300) -> int:
    """``oddLcmM_ne_zero``: the lcm of the odd numbers is not 0.

    >>> odd_lcm_m(0)
    1
    """
    for x in range(bound):
        ensure(odd_lcm_m(x) != 0, x)
    return bound


@theorem("RatioPsi.lcmUpto_eq", SEC)
def check_lcmUpto_eq(bound: int = 300) -> int:
    """``lcmUpto_eq``: ``lcm 1..x = 2^⌊log₂ x⌋ · lcm(odd k ≤ x)``.

    >>> lcm_upto(10), 2 ** nat_log(2, 10) * odd_lcm_m(10)
    (2520, 2520)
    """
    for x in range(bound):
        ensure(lcm_upto(x) == 2 ** nat_log(2, x) * odd_lcm_m(x), x)
    return bound


@theorem("RatioPsi.psi_eq_log_oddLcmM", SEC)
def check_psi_eq_log_oddLcmM(bound: int = 300) -> int:
    """``psi_eq_log_oddLcmM``: ``ψ x = ⌊log₂ x⌋ · log 2 + log (lcm(odd k ≤ x))``.

    >>> abs(chebyshev_psi(10) - (3 * log(2) + log(315))) < 1e-9
    True
    """
    for x in range(bound):
        ensure(_close(chebyshev_psi(x), nat_log(2, x) * log(2) + log(odd_lcm_m(x))), x)
    return bound


@theorem("RatioPsi.log_ratio_eq", SEC)
def check_log_ratio_eq(bound: int = 300) -> int:
    """``log_ratio_eq``: ``log (ratio x) = log (∏ odd k ≤ x, k) - ψ x + ⌊log₂ x⌋ · log 2``.

    >>> abs(log(ratio(27)) - (log(prod_filter_odd(27)) - chebyshev_psi(27)
    ...                       + nat_log(2, 27) * log(2))) < 1e-9
    True
    """
    for x in range(bound):
        rhs = log(prod_filter_odd(x)) - chebyshev_psi(x) + nat_log(2, x) * log(2)
        ensure(_close(log(ratio(x)), rhs), x)
    return bound


@theorem("RatioPsi.ratioError_eq", SEC)
def check_ratioError_eq(bound: int = 300) -> int:
    """``ratioError_eq``: ``ratioError x = (x - ψ x) + ⌊log₂ x⌋ · log 2``.

    >>> abs(ratio_error(50) - ((50 - chebyshev_psi(50)) + 5 * log(2))) < 1e-9
    True
    """
    for x in range(bound):
        ensure(_close(ratio_error(x), (x - chebyshev_psi(x)) + nat_log(2, x) * log(2)), x)
    return bound


@theorem("RatioPsi.log_two_mul_log_le", SEC)
def check_log_two_mul_log_le(bound: int = 5000) -> int:
    """``log_two_mul_log_le``: ``0 ≤ ⌊log₂ x⌋ · log 2 ≤ log x``.

    >>> nat_log(2, 1000) * log(2) <= log(1000)
    True
    """
    for x in range(bound):
        t = nat_log(2, x) * log(2)
        ensure(0 <= t <= (log(x) if x > 0 else 0) + TOL, x)
    return bound


@theorem("RatioPsi.isBigO_ratioError_iff", SEC)
def check_isBigO_ratioError_iff(bound: int = 400) -> int:
    """``isBigO_ratioError_iff``, through the inequality its proof uses: the ratio
    error and ``x - ψ x`` differ by a number in ``[0, log x]``.

    >>> 0 <= ratio_error(100) - (100 - chebyshev_psi(100)) <= log(100)
    True
    """
    for x in range(1, bound):
        d = ratio_error(x) - (x - chebyshev_psi(x))
        ensure(-TOL <= d <= log(x) + TOL, x)
    return bound - 1


@theorem("RatioPsi.log_isBigO_sqrt_mul_log_sq", SEC)
def check_log_isBigO_sqrt_mul_log_sq(bound: int = 100000) -> int:
    """``log_isBigO_sqrt_mul_log_sq``, through the bound its proof uses:
    ``log x ≤ √x · log² x`` for ``x ≥ 3``.

    >>> log(3) <= sqrt(3) * log(3) ** 2
    True
    """
    for x in range(3, bound):
        ensure(log(x) <= sqrt(x) * log(x) ** 2, x)
    return bound - 3


@theorem("RatioPsi.rh_iff_ratioError_of_vonKoch", SEC)
def check_rh_iff_ratioError_of_vonKoch(bound: int = 400) -> int:
    """``rh_iff_ratioError_of_vonKoch`` cannot be tested by computation. This
    checks the finite fact it predicts on the range: ``|ratioError x| ≤ √x · log² x``
    for ``3 ≤ x < bound``. Such a check says nothing about RH.

    >>> abs(ratio_error(300)) <= sqrt(300) * log(300) ** 2
    True
    """
    for x in range(3, bound):
        ensure(abs(ratio_error(x)) <= sqrt(x) * log(x) ** 2, x)
    return bound - 3


if __name__ == "__main__":
    import doctest
    doctest.testmod()
