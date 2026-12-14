# 2. A local density estimate with a power saving at two slopes

Let $\rho(n)=\varphi(n)/n$ and put

$$
\mathcal D=\{2^j p:j\ge1,\ p\ \text{an odd prime}\}.
$$

Fix $X$ sufficiently large. Write $L=\log X$, $\eta=1/2000$, $W=X^{0.98}$, and $\kappa=10^{-5}$. A chain here has nondecreasing totients and lies in $(X,2X]$. Partition this range from the left into intervals of length $W$, ignoring the final partial interval.

**Lemma.** One can delete $O(X^{1-\kappa})$ terms of the chain, including the partial interval, so that in each full interval $I$ the remaining terms either

- consist entirely of primes,
- belong entirely to $\mathcal D$, or
- number at most $0.55 W/L$.

The third bound is deliberately below the density of the first few layers of $\mathcal D$. Only the *total* number of deletions has a power saving. The estimate within the third case uses much weaker savings.

## 1. Preliminary deletions

Write $n=mp$ with $p$ its largest prime factor. By [Note 1](01-concentration.md) with $Y=X^\eta$, the terms with second largest prime factor greater than $X^\eta$, counted with multiplicity, number

$$
O(X^{1-\eta/40}L^2)=O(X^{1-\kappa}).
$$

Delete them. Every prime factor of $m$ is now at most $X^\eta$. Also delete all multiples of prime powers $s^e>X^\eta$, $e\ge2$. Their number is $O(X^{1-\eta/2}L)$. Indeed, for each $e\le\log_2(2X)$ the sum of $k^{-e}$ over integers $k>X^{\eta/e}$ is at most $X^{-\eta}+X^{-\eta(1-1/e)}/(e-1)$ by the integral test. A larger exponent cannot occur.

Delete whole intervals in which the span of the selected $\varphi$ values exceeds $X^{0.99}$. The sum of the spans is at most $2X$ by monotonicity, so this and the partial interval cost $O(X^{0.99})$. In each surviving interval the selected values of $\rho(n)$ lie in a single interval of length at most $4X^{-0.01}$, since $n>X$, $\varphi(n)\le n$ and the horizontal span is at most $W$.

## 2. Small cofactors and the two special slopes

Call $m\le X^{4\eta}$ small. Then $p>m$ and $\rho(n)=\rho(m)(1-1/p)$ differs from $\rho(m)$ by at most $X^{-1+4\eta}$. Distinct fractions $\rho(m)$ of this kind differ by at least $X^{-8\eta}$. Thus all small cofactors in a surviving interval have one common ratio.

We use [Tao, Lemma 2.1 and Remarks 2.2–2.3](https://arxiv.org/abs/2309.02325). For clarity, cancellation of common prime factors in two equal products of $(s-1)/s$ leaves no factors. Otherwise the largest remaining prime divides only one side after cross multiplication. So the ratio determines the set $R$ of prime factors, and the sum of $1/m$ in the full class is $\prod_{s\in R}(s-1)^{-1}$ by geometric series. This is at most $1/2$ except for $m=1$ or the class $m=2^j$, $j\ge1$. Those classes give primes and $\mathcal D$, respectively.

For any other class the count per interval $(t,t+W]$ is at most

$$
\sum_m\left(\pi((t+W)/m)-\pi(t/m)\right)
\le\left(\frac{1}{2(1-4\eta)}+o(1)\right)W/L.
$$

The sum is over small members of the class. This uses the uniform short-interval prime number theorem, for example [Guth–Maynard, Corollary 1.3](https://arxiv.org/pdf/2405.20552#page=2). With $u=t/m$ the length $W/m$ is between $u^{0.9}$ and $u^{0.99}$ for large $X$. Rounding endpoints changes the count by at most a constant per $m$.

## 3. Large cofactors near a special slope

In an interval containing a small cofactor from either exceptional class, every retained term has $|\rho(n)-b|\le 6X^{-0.01}$ for $b=1$ or $1/2$. We now delete large cofactors in this band **globally**.

If $m>X^{4\eta}$, all its full prime-power factors are at most $X^\eta$ by Section 1. They are also full prime-power factors of $n$ unless $p\mid m$. In this latter case $p\le X^\eta$ and every full prime power of $n$ is at most $X^\eta$, so we work with $n$ itself. In either case one can multiply successive coprime full powers until first reaching $X^\eta$, obtaining $n=du$ with

$$
X^\eta\le d\le X^{2\eta},\qquad (d,u)=1.
$$

Fix $u\le2X^{1-\eta}$. Since $\rho(u)\gg 1/L$ by Mertens' product bound, $\rho(d)$ is confined to an interval of length $O(L X^{-0.01})$ for each $b$. This is less than the separation $X^{-4\eta}$ of different possible ratios. A fixed ratio fixes the radical of $d$. For a given radical with $k$ primes, there are at most $\binom{\lfloor\log_2(2X)\rfloor}{k}$ choices of positive exponents with sum at most $\lfloor\log_2(2X)\rfloor$. Since $k!\le 2X$, we have $k=O(L/\log L)$ and this binomial coefficient is $X^{o(1)}$ uniformly. Thus the entire deletion costs $O(X^{1-\eta+o(1)})$.

## 4. Large cofactors in any other interval

It remains to show that in any surviving interval the large cofactors contribute $o(W/L)$, uniformly. This is a bound on the terms being counted, with **no further global deletions**. Put

$$
U=\exp(L^{0.6}),\qquad B=L^{12}.
$$

For any divisor $d\le W$, at most $2W/d$ integers in the interval are multiples of $d$. We apply this elementary observation several times.

**Many prime factors.** If $\Omega(n)\ge L^{0.3}$, counted with multiplicity, the product $d$ of the smallest $k=\lfloor L^{0.3}/4\rfloor$ factors is at most $(2X)^{1/4}$ by comparing average logarithms. Their total contribution is bounded by

$$
2W(3/2)^{-k}\sum_{d\le2X}\frac{(3/2)^{\Omega(d)}}d
\ll W(3/2)^{-k} L^2=o(W/L).
$$

The Euler product bound follows by expanding the logarithms of $(1-3/(2s))^{-1}$ over primes $s\le 2X$ and using Mertens' theorem. Terms with $s^2\mid n$ for some prime $s>U$ also contribute only $O(W/U+\sqrt X)$, by counting multiples with the endpoint error included.

**Three close factors.** For the remaining terms the product of all prime factors at most $U$ is at most $\exp(L^{0.9})=X^{o(1)}<X^\eta$ for sufficiently large $X$. A large $m$ therefore has at least three distinct prime factors above $U$, all at most $X^\eta$. Write $p_1<p_2<p_3$ for the three smallest prime factors of $m$ above $U$, in increasing order. If both successive ratios are at most $B$, then $p_2,p_3\in(p_1,p_1 B^2]$. The joint divisor $p_1p_2p_3$ is below $W$. The count is at most

$$
2W\sum_{U<s\le X^\eta,\ s\ \mathrm{prime}}\frac1s
\left(\sum_{s<r\le s B^2,\ r\ \mathrm{prime}}\frac1r\right)^2
\ll W(\log L)^3 L^{-1.2}=o(W/L).
$$

The inner sum is $O(\log B/\log s)$ by dyadic summation of the Chebyshev upper bound. The outer reciprocal sum is $O(\log L)$.

**A separated factor.** Otherwise choose $s=p_i$ with $i=1$ or $2$ and $p_{i+1}>Bs$. Let $d=us$ be the product of all factors of $n$ up through $s$, including multiplicity. Here $s\nmid u$, $d\le X^{2\eta+o(1)}<W$ and every remaining factor exceeds $Bs$. Thus

$$
|\rho(n)-\rho(u)(1-1/s)|\ll L/(Bs)
$$

by the product formula. Fix $u$ and a dyadic range $P\le s<2P$ meeting $(U,X^\eta]$. Since $\rho(n)$ is confined to a single interval, $\rho(u)(1-1/s)$ ranges in an interval of length $O(X^{-0.01}+L/(BP))$. Its derivative as a function of $s$ is $\gg 1/(LP^2)$. Even counting all integers $s$ gives

$$
\sum_{\text{possible }s}1/s\ll P^{-1}+LP X^{-0.01}+L^2/B.
$$

Multiply by $2W/u$ and sum over $u\le 2X$ and $O(L)$ possible dyadic ranges. The result is

$$
\ll W L^2(U^{-1}+L X^{\eta-0.01}+L^2/B)=o(W/L).
$$

Together these cases prove the required local bound. Combining it with Section 2 costs less than $0.55 W/L$ for large $X$. Sections 1 and 3 account for all deletions. This proves the lemma.
