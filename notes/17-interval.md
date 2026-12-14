# 17. A single subinterval test and 3030 terms near an endpoint

Use the strict composite blocks of [Note 10](10-obstructions.md). Write $a=\varphi(c_1)$ and $x=c_k$. For real $t$ use $\pi(t)=\pi(\lfloor t\rfloor)$.

**Proposition (finite range).** Suppose a positive block is minimal under deleting terms and ends at $10^{10}\le x\le4\cdot 10^{18}$. At least **3030 of its terms** are in

$$
((\sqrt x-1)^2,x].
$$

At most one of those terms is a square. In addition, if $y=(\sqrt a+1)^2\ge10^{10}$ then at least 3030 of the block's totients belong to $[a,y)$. The two groups need not coincide.

The proof uses our [grid computation](../checks/cells.txt) and the published record gap data of [Oliveira e Silva, Herzog and Pardi, Table 8, p. 2050](https://denisevellachemla.eu/empirical-verification-of-the-even-CG.pdf#page=18), [DOI](https://doi.org/10.1090/S0025-5718-2013-02787-1). This range concerns a **necessary condition**. The primality computations here do not evaluate a single longest increasing subsequence.

## 1. A general equivalent condition

For every composite block, there must exist **one** interval $(u,v]$ with $a\le u<v\le x$ such that

$$
\#\{i: c_i>u,\ \varphi(c_i)<v\}\le \pi(v)-\pi(u). \tag{17.1}
$$

This is equivalent to the exact conjecture. The count on the left measures the windows $(\varphi(c_i),c_i]$ meeting $(u,v]$.

Indeed, if the conjecture holds, take $(a,x]$ by the local bound of [Note 4](04-exact.md). Conversely, take a minimal positive block if any violation exists. The prefix of terms through $u$ costs at most $\pi(u)-\pi(a)$ primes, and the suffix with totients at least $v$ costs at most $\pi(x)-\pi(v)$ by minimality. Both subblocks are proper, allowing the empty block. They are disjoint since $\varphi(c_i)<c_i$. Subtracting from $k=\pi(x)-\pi(a)+1$ gives

$$
\#\{i:c_i>u,\ \varphi(c_i)<v\}\ge \pi(v)-\pi(u)+1  \tag{17.2}
$$

for **every** such interval. This proves the equivalence and gives (17.2) for real endpoints too.

[The Lean theorem erdos49_one_interval](../formal/Reduction.lean) verifies the equivalence using integer endpoints. It allows an arbitrary containing window with left endpoint at least $2$ and at most the first totient. It uses strong induction on the length of this window and the two strictly shorter windows outside the chosen interval. The numerical statements below are separate written and computational arguments.

## 2. Two lower bounds for prime counts

For every real $10^{10}\le t\le4\cdot10^{18}$ we use

$$
\pi(t)-\pi((\sqrt t-1)^2)\ge3029,\qquad
\pi(t)-\pi(t-\sqrt t+1)\ge1000. \tag{17.3}
$$

First consider the grid bands $[D,H]$ below. A cell is $(iW,(i+1)W]$. We tabulate minima over the complete cells with $\lfloor D/W\rfloor-11\le i<\lfloor H/W\rfloor$, counting only primes congruent to $1\bmod s$. The last column is the minimum sum over ten consecutive cells.

| $D/10^9$ | $H/10^9$ | $s$ | $W$ | One cell | Ten cells |
|---:|---:|---:|---:|---:|---:|
| 10 | 40 | 6 | 18180 | 307 | 3550 |
| 40 | 100 | 12 | 36360 | 291 | 3401 |
| 100 | 180 | 18 | 57492 | 296 | 3518 |
| 180 | 500 | 30 | 77130 | 289 | 3391 |
| 500 | 700 | 42 | 128520 | 300 | 3711 |

In each row $11W+2\le 2\sqrt D$ and $5W+1\le\sqrt D$. The ten full cells ending at $\lfloor t/W\rfloor W$ fit in the first interval of (17.3), and the last four fit in the second. These give both bounds.

For the rest, use the following upper bounds $G$ for gaps of consecutive primes with upper endpoint through the stated upper limit. They follow from the record gaps in Table 8.

| Lower limit $d$ | Upper limit | $G$ |
|---:|---:|---:|
| $7\cdot10^{11}$ | $1.3\cdot10^{12}$ | 540 |
| $1.3\cdot10^{12}$ | $5\cdot10^{12}$ | 652 |
| $5\cdot10^{12}$ | $4\cdot10^{18}$ | 1476 |

In the first two rows the next larger record **starts** beyond the upper limit, at $1346294310749$ and $7177162611713$, respectively. For the final row the published counts use the upper prime as cutoff. The prime $4\cdot10^{18}-117$ ensures that the final uncovered distance is at most $117$. To verify this one prime, the [check script](../checks/check_cells.py) factors its predecessor and proves that $2$ has multiplicative order equal to that predecessor.

Thus the distance backwards from $t$ to its last prime is strictly below $G$, and each further step costs at most $G$. Direct integer comparison gives $3029G+1\le2\sqrt d$ and $1000G+1\le\sqrt d$. This proves (17.3), including the final endpoint.

## 3. Applying the interval test

Let $z=(\sqrt x-1)^2$. If $x$ is not a prime square then $\varphi(x)\le z$. For two distinct prime factors with product $x$ this follows from their sum being at least $2\sqrt x$. For at least three factors with multiplicities the deficit is at least $x^{2/3}$. Thus $a\le z$.

If $x$ is a prime square, the second inequality in (17.3) excludes a positive singleton. For any preceding term $c<x$, if it is a prime square then $c\le z$. Otherwise the same deficit argument gives $\varphi(c)\le(\sqrt c-1)^2\le z$ for $c\ge64$, and smaller $c$ are automatically below $z$. Again $a\le z$.

Apply (17.2) with $(u,v]=(z,x]$. All totients are below $x$, so the count is exactly the number of terms exceeding $z$. By (17.3) this is at least $3030$. Only one integer square can occur since the square roots lie in an interval of length one open on the left. Finally $a\le z$ gives $y\le x$. When $y\ge10^{10}$ apply (17.2) with $(a,y]$ and (17.3) at $t=y$, since $(\sqrt y-1)^2=a$.

A further consequence using the dichotomy of Note 10 is that every such minimal block contains at least **3029 nonsquares outside the family $T$** of [Note 7](07-effective.md). In the short case every term is outside $T$. In the other case more than $2\sqrt x$ terms are outside $T$ in the whole block and at most $\sqrt x$ can be squares. In the latter case we do not localize the terms outside $T$ to the final interval.

## Reproduction

~~~sh
c++ -std=c++17 -O3 checks/cells.cpp -o cells
./cells > cells-run.txt
diff -u checks/cells.txt cells-run.txt
python3 checks/check_cells.py
~~~

[The grid sieve](../checks/cells.cpp) marks the indices $j$ of $1+sj$ divisible by primes $p\le\sqrt H$. If $p\mid s$ there are no such indices. Otherwise exactly one residue class of $j$ is removed. All candidates exceed $\sqrt H$, so the survivors are exactly the indicated primes. Counts over ten cells are maintained as a sliding sum. The Python check independently sieves all integers at the ten reported minimizers and checks the numerical margins. The full run is needed to certify that those counts are minima.
