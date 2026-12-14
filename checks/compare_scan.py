"""Compare the all-prefix scan, the reference run and the quotient-sieve checks.

The totals do not independently certify every LIS update. Use --compare in
scan.cpp for the pointwise comparisons through twenty million.
"""
from math import isqrt
from pathlib import Path
import re


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    root = Path(__file__).resolve().parent
    # scan.cpp uses unsigned 64-bit j*j when marking base primes, j=p^2
    # initially. For p<=100000 the only possible wraps there are 1..5.
    # No p^4 lands in a wrapped interval of width N. Odd p cannot give
    # an exact multiple of 2^64. After any successful test j<=100000,
    # so j+2*p is small enough for ordinary multiplication.
    bound = 10**10
    assert 100000**4 < 6 * 2**64
    for k in range(1, 6):
        lo = k * 2**64
        assert isqrt(isqrt(lo)) == isqrt(isqrt(lo + bound))
    print("Base-prime marking comparisons passed")

    ref = (root / "scan-reference.txt").read_text().splitlines()
    run = (root / "ten-billion.txt").read_text().splitlines()
    audit = (root / "audit.txt").read_text().splitlines()
    assert ref[-2:] == ["All prefixes 2..20000000 passed",
                        "All totients and tail updates matched reference"]
    assert ref[:-2] == run[:5]
    assert run[:4] == [f"Composite terminal tie {n}" for n in (4, 9, 25, 121)]
    assert run[-1] == f"All prefixes 2..{bound} passed"
    assert len(audit) == len(run) - 5 == 13
    limits = [2*10**7, 10**8, 10**9, 2*10**9, 3*10**9, 4*10**9, 4200000000]
    limits.extend(i * 10**9 for i in range(5, 11))
    for n, line, check in zip(limits, run[4:-1], audit):
        match = re.fullmatch(r"Through (\d+)  f = pi = (\d+)  sum_phi = (\d+)  ties = 4", line)
        assert match and int(match[1]) == n
        assert check == f"N={n} pi={match[2]} sum_phi={match[3]}"
    print("Verified 13 pairs of totals and reference-run agreement")


if __name__ == "__main__":
    main()
