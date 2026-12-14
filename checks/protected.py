"""Finite stress check for Note 8. Run with Python 3, assertions enabled.

This truncates the interval family BEFORE protecting leaves. It tests the
combinatorial rule on finite families, not the infinite deletion theorem.
"""
from bisect import bisect_left
from math import isqrt

LIMIT = 1_000_000
prime = bytearray(b"\1") * (LIMIT + 1)
prime[0:2] = b"\0\0"
for p in range(2, isqrt(LIMIT) + 1):
    if prime[p]:
        for i in range(p * p, LIMIT + 1, p):
            prime[i] = 0

intervals = []
leaves, protected = set(), set()
last_endpoint = last_nonleaf = last_leaf = 0
for n in range(6, LIMIT + 1, 2):
    length = n & -n
    if not prime[n // length]:
        continue
    left = n - length
    # A shorter interval lies inside iff its endpoint is in (left,n).
    # All earlier endpoints are distinct. The intervals are laminar.
    intervals.append((left, n, length.bit_length() - 1))
    if last_endpoint <= left:
        leaves.add(n)
        last_leaf = n
    else:
        if last_nonleaf <= left:
            assert last_leaf > left
            protected.add(last_leaf)
        last_nonleaf = n
    last_endpoint = n


def check(removed):
    assert removed <= leaves - protected
    # Recompute the best strict chain from scratch by patience sorting.
    tails, previous, count = [], 0, 0
    for left, n, _ in intervals:
        if n not in removed:
            assert (previous <= left) == (n in leaves)
            previous = n
            count += n in leaves
            value = left // 2
            at = bisect_left(tails, value)
            if at == len(tails):
                tails.append(value)
            else:
                tails[at] = value
        assert len(tails) == count
    return count


print("cutoff", LIMIT, "intervals", len(intervals), "leaves", len(leaves),
      "protected", len(protected))
for r in range(1, 9):
    layer = [n for _, n, level in intervals if level == r]
    eligible = set(layer[1::2]) & (leaves - protected)
    print("r", r, "remove every eligible endpoint", len(eligible),
          "remaining optimum", check(eligible))
print("remove every unprotected leaf, remaining optimum", check(leaves - protected))
