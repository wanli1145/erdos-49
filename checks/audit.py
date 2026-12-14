"""Independent integer checksums for the totient scans.

Run with Python 3.8+ and one or more nonnegative cutoffs, for example
    python3 checks/audit.py 20000000 10000000000

Both algorithms store O(sqrt(n)) integers. They check the prime count and
the sum of the totients including phi(1) = 1. They do not compute the LIS.
"""

import argparse
from math import isqrt


def prime_count(n):
    """Count primes through n by sieving counts at distinct floor quotients."""
    if n < 2:
        return 0
    root = isqrt(n)
    last = n // (root + 1)
    # Start with odd integers >= 3. low[v] counts up to v, high[i] up to n//i.
    low = [0] + [(v - 1) // 2 for v in range(1, root + 1)]
    high = [0] + [(n // i - 1) // 2 for i in range(1, last + 1)]
    for p in range(3, root + 1, 2):
        before = low[p - 1]
        if low[p] == before:
            continue
        # For v >= p^2 remove p*m with m >= p and no smaller prime factor.
        # Descending v preserves counts at floor(v/p) until used.
        square = p * p
        split = last // p
        for i in range(1, split + 1):
            high[i] -= high[i * p] - before
        for i in range(split + 1, min(last, n // square) + 1):
            high[i] -= low[n // (i * p)] - before
        for v in range(root, square - 1, -1):
            low[v] -= low[v // p] - before
    return high[1] + 1  # Include 2.


def totient_sum(n):
    """Compute S(n) = sum_{k<=n} phi(k) by divisor inversion."""
    if n == 0:
        return 0
    root = isqrt(n)
    limit = min(n, 8 * root)
    # Invert sum_{d|k} phi(d) = k by subtracting each proper divisor's
    # contribution. Retain the individual values only through sqrt(n).
    low = list(range(limit + 1))
    for d in range(1, limit // 2 + 1):
        value = low[d]
        for k in range(2 * d, limit + 1, d):
            low[k] -= value
    phi = low[:root + 1]
    for k in range(1, limit + 1):
        low[k] += low[k - 1]
    if limit == n:
        return low[n]

    # Summing the divisor identity gives sum_{d<=v} S(v//d) = v*(v+1)/2.
    # For d > t = v//(s+1), the terms together contribute
    # sum_{k<=s} phi(k)*(v//k - t). All larger quotients use already
    # computed values since (n//i)//d = n//(i*d).
    last = n // (limit + 1)
    high = [0] * (last + 1)
    for i in range(last, 0, -1):
        v = n // i
        s = isqrt(v)
        t = v // (s + 1)
        value = v * (v + 1) // 2 + t * low[s]
        for k in range(1, s + 1):
            value -= phi[k] * (v // k)
        split = last // i
        for d in range(2, split + 1):
            value -= high[i * d]
        for d in range(split + 1, t + 1):
            value -= low[v // d]
        high[i] = value
    return high[1]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="+", help="nonnegative cutoff")
    args = parser.parse_args()
    if min(args.n) < 0:
        parser.error("cutoffs must be nonnegative")
    for n in args.n:
        print(f"N={n} pi={prime_count(n)} sum_phi={totient_sum(n)}", flush=True)


if __name__ == "__main__":
    main()
