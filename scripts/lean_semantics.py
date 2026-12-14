"""Lean's arithmetic, reproduced in Python.

CRT.lean works with Lean's natural numbers `Nat` and integers `Int`. A few of
their operations differ from Python's at the edges, and the checks in this
folder must follow Lean exactly, so every module uses these helpers instead of
Python's own operators:

======================  ==========================  ==========================
Lean                    Python helper               differs from Python when
======================  ==========================  ==========================
``x % m``  (Nat)        ``nmod(x, m)``              ``m = 0``: Lean gives ``x``
``x / m``  (Nat)        ``ndiv(x, m)``              ``m = 0``: Lean gives ``0``
``a - b``  (Nat)        ``tsub(a, b)``              ``a < b``: Lean gives ``0``
``x % m``  (Int)        ``emod(x, m)``              ``m < 0``: Lean's result is
                                                    in ``0 … |m| - 1``
``z.toNat``             ``to_nat(z)``               negative ``z`` gives ``0``
``a ∣ b``               ``dvd(a, b)``               ``0 ∣ b`` iff ``b = 0``
``Nat.Coprime a b``     ``coprime(a, b)``           (none)
``Nat.gcd``, ``lcm``    ``gcd``, ``lcm``            (none)
======================  ==========================  ==========================

Examples
--------
>>> nmod(7, 0), ndiv(7, 0), tsub(3, 5)
(7, 0, 0)
>>> emod(-1, 5), emod(17, -3), -1 % 5, 17 % -3
(4, 2, 4, -1)
>>> dvd(0, 0), dvd(0, 4), dvd(3, 12)
(True, False, True)
"""

from math import gcd, lcm

__all__ = ["nmod", "ndiv", "tsub", "emod", "to_nat", "dvd", "coprime",
           "gcd", "lcm", "is_prime_power"]


def nmod(x: int, m: int) -> int:
    """Lean's ``x % m`` on natural numbers: ``x % 0 = x``.

    >>> nmod(17, 5), nmod(17, 0)
    (2, 17)
    """
    return x if m == 0 else x % m


def ndiv(x: int, m: int) -> int:
    """Lean's ``x / m`` on natural numbers: ``x / 0 = 0``.

    >>> ndiv(17, 5), ndiv(17, 0)
    (3, 0)
    """
    return 0 if m == 0 else x // m


def tsub(a: int, b: int) -> int:
    """Lean's truncated subtraction on natural numbers: ``a - b = 0`` if ``a < b``.

    >>> tsub(5, 3), tsub(3, 5)
    (2, 0)
    """
    return a - b if a >= b else 0


def emod(x: int, m: int) -> int:
    """Lean's ``x % m`` on integers (Euclidean): the result is in ``0 … |m|-1``.

    ``x % 0 = x``, and ``x % (-m) = x % m``.

    >>> emod(-1, 2), emod(-1, -2), emod(-7, 0)
    (1, 1, -7)
    """
    return x if m == 0 else x % abs(m)


def to_nat(z: int) -> int:
    """Lean's ``Int.toNat``: negative integers become ``0``.

    >>> to_nat(5), to_nat(-5)
    (5, 0)
    """
    return z if z > 0 else 0


def dvd(a: int, b: int) -> bool:
    """Lean's ``a ∣ b``: some ``c`` has ``b = a * c``. So ``0 ∣ b`` iff ``b = 0``.

    >>> dvd(4, 12), dvd(5, 12), dvd(0, 0), dvd(-3, 6)
    (True, False, True, True)
    """
    return b == 0 if a == 0 else b % abs(a) == 0


def coprime(a: int, b: int) -> bool:
    """Lean's ``Nat.Coprime a b``: ``gcd a b = 1``. Note ``coprime(0, 1)``.

    >>> coprime(4, 9), coprime(4, 6), coprime(0, 1), coprime(0, 0)
    (True, False, True, False)
    """
    return gcd(a, b) == 1


def is_prime_power(n: int) -> bool:
    """True when ``n = p ** j`` for a prime ``p`` and some ``j ≥ 0``.

    ``1 = p ** 0`` counts. Used to test the hypothesis
    ``∀ p j, Prime p → p ^ j ≠ n`` of Theorem 6.

    >>> [n for n in range(1, 30) if not is_prime_power(n)]
    [6, 10, 12, 14, 15, 18, 20, 21, 22, 24, 26, 28]
    """
    if n == 1:
        return True
    for p in range(2, n + 1):
        if n % p == 0:          # p is the smallest prime factor
            while n % p == 0:
                n //= p
            return n == 1
    return False
