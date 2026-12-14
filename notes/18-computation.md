# 18. Full prefix scan and a larger effective family

## 1. All integers through ten billion

For every integer $2\le N\le M=10^{10}$ the [scan](../checks/ten-billion.txt) gives

$$
f(N)=\pi(N).
$$

At $M$ the common value is $455052511$. Over all these cutoffs the only composite endpoints $n$ at which a chain **ending at $n$** attains $\pi(n)$ are $4,9,25,121$. This is finite computer evidence. The analytic extensions below depend on it.

[The C++ program](../checks/scan.cpp) runs a segmented totient sieve and a strict longest-increasing-subsequence calculation. It tests equality after **each** update, including composites, and exits on the first mismatch. The printed checkpoints are a subset of the tests.

* In a block each integer starts with its power of two removed, and the totient of that power as its partial value. Each odd prime power $p^j$ through $M$ with $p\le\sqrt M$ divides the remaining cofactor of each multiple by $p$ once and multiplies the partial value by $p-1$ for $j=1$, by $p$ otherwise. The division is exact. The inverse of odd $p$ modulo $2^{64}$ gives the same quotient in unsigned arithmetic. At the end the cofactor is one or a prime above $\sqrt M$. Primality of $n\ge2$ is equivalent to $\varphi(n)=n-1$.
* We start at $2$ because $\varphi(1)=\varphi(2)=1$. For all inputs the key $\lfloor\varphi(n)/2\rfloor$ preserves strict order since every value above one is even. The set bits at level zero represent the sorted least tail keys for lengths $1,2,\ldots$. Each higher level marks nonempty words at the preceding level. On input $k$ replace the first key at least $k$, or insert if none exists. Equality leaves the set unchanged. The invariant is the one proved in [Note 7](07-effective.md). The new term can end a longest chain exactly when its key equals the final key after this operation.
* The implementation uses a 128-bit unsigned total for the sum of totients. The final sum, including $\varphi(1)=1$, is $30396355092886216366$, above $2^{64}-1$. Only the LIS and prime counts determine success. At checkpoints the program also recomputes the number of set bits and verifies all hierarchy summaries.

The [reference mode](../checks/scan-reference.txt) directly compares each totient and tail replacement with an ordinary totient sieve and sorted vector through $2\cdot10^7$. The earlier [prefix-maximum computation](../checks/twenty-million.txt) also covers that smaller range. For all 13 checkpoints [a separate Python calculation](../checks/audit.py) uses a quotient sieve for $\pi$ and divisor inversion for $\sum\varphi$. Its [totals](../checks/audit.txt) agree. It does not recompute the LIS.

The program deliberately caps $N$ at $10^{10}$. In particular, the initial test of $j^2\le N$ with $j=p^2$ in the sieve for base primes can wrap in unsigned arithmetic. For this cap it gives the ordinary comparison. For $1\le k\le5$ there is no fourth power in $(k2^{64},k2^{64}+10^{10}]$ by integer fourth roots, and odd $p$ cannot give equality at the left endpoint. Also $100000^4<6\cdot2^{64}$. After a successful test $j\le100000$. These margins are checked in [compare_scan.py](../checks/compare_scan.py). The code and the argument are specific to the stated range.

~~~sh
c++ -std=c++17 -O3 checks/scan.cpp -o scan
./scan 20000000 --compare > small.txt
diff -u checks/scan-reference.txt small.txt
./scan 10000000000 > full.txt
diff -u checks/ten-billion.txt full.txt
python3 checks/audit.py 20000000 100000000 1000000000 2000000000 3000000000 4000000000 4200000000 5000000000 6000000000 7000000000 8000000000 9000000000 10000000000 > totals.txt
diff -u checks/audit.txt totals.txt
python3 checks/compare_scan.py
python3 checks/constants.py
python3 checks/extension.py
~~~

Use Clang or GCC with unsigned 128-bit integers and the usual bit-count builtins. The bit hierarchy uses about 635 MB at the full cutoff. See [Note 17](17-interval.md) for the separate prime-window computations.

## 2. Extending the initial unrestricted segment to $2^{32}$

Define $T$ as in [Note 7](07-effective.md) with $B=2^{32}$ in place of $10^7$. In particular we can keep every integer through $B$, all primes, the indicated layers $2^j p$ with $2^j\le V(n)$ and the allowed sparse family $R$. For this $T$ the dichotomy of [Note 10](10-obstructions.md) holds above $M$ even with the threshold raised to $F_3(x)=3\sqrt x+x/(100\log^3 x)$, and no positive block can end through $M$. Thus **for every cutoff $N\ge2$** the maximum on $T$ is $\pi(N)$.

Here are the changes to the proof. Put $u=\log x$ and $J=\lfloor\log_2 V(x)\rfloor$ for $x>M$. Now $u>23$, $J\ge4$ and

$$
\pi(B)-S_4(B)=959035,\qquad \pi(B)<S_5(B).
$$

These are checked by the [quotient sieve](../checks/extension.py). For $J=4$ the decreasing ratio bound in Note 7, §2 at $u=23$, $\lambda=0.69315$ gives $S_4(x)<0.9975x/(u-1)$. Thus

$$
\pi(x)-S_4(x)>0.0025x/(u-1)+0.93x/u^3
>959035+3\sqrt x+0.51x/u^3 .
$$

Indeed the first term covers $959035$, and $0.42\sqrt x/u^3>3$ at $M$ and increases thereafter. For $J\ge5$ the large-layer margin of Note 10 still works since $0.03\cdot2^{32}>3\cdot45^3$. In the case $a\le B$ the initial cost is therefore covered. For $a>B$ use the same comparisons. In particular when $x/2<a\le x(1-1/u)$ the coefficient $0.83u-1$ of $x/u^3$ exceeds $0.51+3u^3/\sqrt x$. When $x-a<x/u$, every term exceeds $B$ since $x(1-1/u)>M/2>B$. This proves the dichotomy.

In particular the exact formula with all prime squares in Note 10 holds with this larger $T$, for every $N\ge2$. As before, the formula leaves open the possible existence of empty windows.

## 3. Adding all powers and neighbors of squares through $4\cdot10^{18}$

The scan and [Note 17](17-interval.md) together imply that **any** counterexample through $4\cdot10^{18}$ must contain a positive subblock with at least 3030 selected composites in $((\sqrt x-1)^2,x]$ for some $M<x\le4\cdot10^{18}$. Indeed take a positive block by Note 5 and then a minimal positive subblock. The latter cannot end through $M$.

More generally we may add an arbitrary set $Q$ of composites to the enlarged $T$, subject to two conditions for every $M<x\le4\cdot10^{18}$.

1. Its strict maximum through $x$ is at most $F_3(x)=3\sqrt x+x/(100\log^3 x)$.
2. Its strict maximum inside $((\sqrt x-1)^2,x]$ is at most $3029$.

Then for every $2\le N\le4\cdot10^{18}$ we have $f_{T\cup Q}(N)=\pi(N)$. A minimal positive block would violate the dichotomy in Section 2 if it were long, by the first condition. Otherwise all its terms would be outside $T$ and hence in $Q$, contradicting the second condition by Note 17.

**Example.** We can include every perfect power, all composite neighbors $m^2\pm1$ and 3000 more arbitrary composites simultaneously. For the first condition an upper bound on the number added is

$$
3\sqrt x+x^{1/3}+x^{1/5}+x^{1/7}+(\log_2 x)x^{1/11}+3000 .
$$

Use the squares and their neighbors with $m\ge2$ for the first term. Even the choices $m^2-1$ with $m\ge2$ number at most $\sqrt{x+1}-1\le\sqrt x$. Every nonsquare perfect power has an odd prime exponent at least three. Separate exponents $3,5,7$ from those at least $11$. For the remaining terms the comparison with $x/(100\log^3 x)$ holds at $M$ by $2155+100+27+34\cdot9+3000<10^{10}/(100\cdot24^3)$ and each ratio decreases. For the second condition take square roots. The transformed interval has length one and excludes the left endpoint. It contains at most one integer and at most one $\sqrt{m^2-1}$ since these latter values are spaced more than one apart. There are at most two values $\sqrt{m^2+1}$ since consecutive ones are more than $1/2$ apart. For each fixed exponent $e\ge3$ the values $m^{e/2}$ are also spaced by more than one. There are just 17 possible odd prime exponents below 62, and $2^{62}>4\cdot10^{18}$. Even after adding 3000 further terms the count stays below 3030.

This last result uses external prime gap data. It gives no unrestricted scan beyond $10^{10}$ and no infinite-range assertion for this example.
