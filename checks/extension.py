"""Exact numerical checks for the extension to B=2^32 in Note 18."""
from fractions import Fraction as F
from math import factorial
from audit import prime_count


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    values = [prime_count(2**j) for j in range(27, 33)]
    print("pi(2^j), j=27..32:", values)
    delta = values[-1] - sum(values[-5:-1])
    assert delta == 959035 < values[0]
    # log(2) as in constants.py. Check 23 < log(10^10) < 24 by
    # exponentiating. The geometric tail majorant uses 23/82.
    top = sum(F(23**j, factorial(j)) for j in range(81))
    top += F(23**81, factorial(81)) / (1 - F(23, 82))
    low = sum(F(24**j, factorial(j)) for j in range(81))
    assert top < 10**10 < low
    u = F(23)
    ratio = sum((u-1)/(u-i*F(".69315")-F("1.1"))/2**i for i in range(1, 5))
    assert ratio < F(".9975")
    assert F(".0025")*10**10/23 > delta
    assert F(".42")*10**5 > 3*24**3
    assert 2155**3 > 10**10 and 2**34 > 10**10
    assert 27**7 > 10**10 and 9**11 > 10**10
    assert 2155 + 100 + 27 + 34*9 + 3000 < F(10**10, 100*24**3)
    assert 2**62 > 4*10**18
    print("Initial cost", delta, "and all numerical margins passed")


if __name__ == "__main__":
    main()
