"""Check the boundary prime, the interval margins and all reported minima locations.

The ordinary full sieves below independently recount the ten displayed examples.
Verifying minimality over the complete grids requires the C++ scan in cells.cpp.
"""
from pathlib import Path
from math import isqrt


def prime_table(n):
    table = bytearray(b"\x01") * (n + 1)
    table[:2] = b"\0\0"
    for i in range(2, isqrt(n) + 1):
        if table[i]:
            table[i*i::i] = bytes((n - i*i)//i + 1)
    return [j for j, value in enumerate(table) if value]


def recount(a, length, s, primes):
    """Sieve every integer in (a, a+length] before inspecting the given class."""
    block = bytearray(b"\x01") * length
    assert a % s == length % s == 0
    for p in primes:
        if p*p > a + length:
            break
        start = (-1 - a) % p
        block[start::p] = bytes((length - 1 - start)//p + 1)
    return sum(block[::s])


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    high = 4 * 10**18
    # The multiplicative order of 2 modulo witness is exactly witness-1.
    witness = high - 117
    residual = witness - 1
    assert pow(2, witness - 1, witness) == 1
    for q in (2, 3, 19, 157, 547, 25657, 15924371):
        assert all(q % d for d in range(2, isqrt(q) + 1))
        assert residual % q == 0 and pow(2, (witness-1)//q, witness) != 1
        while residual % q == 0:
            residual //= q
    assert residual == 1
    print("Verified prime", witness)
    # The gap bounds themselves use Table 8 of Oliveira e Silva, Herzog, Pardi.
    for lower, gap in [(700*10**9, 540), (1300*10**9, 652), (5*10**12, 1476)]:
        assert (3029*gap + 1)**2 <= 4*lower
        assert (1000*gap + 1)**2 <= lower
    print("Gap margins passed")

    lines = Path(__file__).with_name("cells.txt").read_text().splitlines()
    start = 10**10
    limit = 700*10**9
    primes = prime_table(isqrt(limit))
    for line in lines:
        vals = line.split()
        row = dict(zip(vals[::2], map(int, vals[1::2])))
        d, h, s, w = (row[k] for k in ("D", "H", "modulus", "width"))
        assert start == d < h <= limit
        assert (11*w + 2)**2 <= 4*d and (5*w + 1)**2 <= d
        assert row["cells"] == h//w - d//w + 11
        for length, left, val, bound in [(w, "first_left", "min", 250),
                                         (10*w, "left10", "min10", 3029)]:
            a = row[left]
            assert a % w == 0 and (d//w - 11)*w <= a and a + length <= h
            assert recount(a, length, s, primes) == row[val] >= bound
        print("Recounted", d, h, row["min"], row["min10"])
        start = h
    assert start == limit


if __name__ == "__main__":
    main()
