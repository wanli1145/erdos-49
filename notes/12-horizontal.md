# 12. Sparse chains on intervals with no restriction on the vertical span

Write $\mathcal D=\{2^j p:j\ge1,\ p\text{ odd prime}\}$, $L=\log X$. Fix $\epsilon>0$. If $I\subseteq[X,2X]$ is any interval of length $H\ge X^{2/3+\epsilon}$, a chain of nondecreasing totients in $I$ containing neither primes nor members of $\mathcal D$ has size at most

$$
(1/2+o_\epsilon(1))H/L.
$$

The estimate is uniform in $I$. In particular, it does not assume the totients in the interval have span $O(H)$. This matters at the boundary between the last selected dyadic term and the next selected prime.

## 1. Initial reductions

We may reduce $\epsilon$ to at most $1/4$. Set $U=\exp(L^{0.6})$. The many-factor estimate of [Note 2, §4](02-local.md) still applies with $H$ as interval length since its divisors are at most $(2X)^{1/4}$. At cost $o(H/L)$ discard integers with $\Omega(n)\ge L^{0.3}$ and also integers divisible by $s^2$ for a prime $s>U$. The latter cost $O(H/U+\sqrt X)$. Write $u$ for the part of $n$ supported on primes through $U$. Thus $u\le\exp(L^{0.9})=X^{o(1)}$. There is at least one prime factor above $U$.

For terms with just one such prime, write $n=up$. Partition $I$ into cells of width $H X^{-0.05}$ and discard the last partial cell. Discard cells where the totient span exceeds $X^{0.98}$. Since the sum of spans is at most $2X$, all these cell losses are $o(H/L)$. In a remaining cell $\rho(n)=\varphi(n)/n$ varies by $O(X^{-0.02})$ and is within $X^{-1+o(1)}$ of $\rho(u)$. Distinct possible ratios $\rho(u)$ have separation at least $\exp(-2L^{0.9})$, so all such $u$ in a cell have one ratio. Their reciprocal sum is at most $1/2$ by Note 2, §2 since the two exceptional classes were excluded. The [short-interval prime number theorem of Guth and Maynard, Corollary 1.3](https://arxiv.org/pdf/2405.20552#page=2) gives a bound of $(1/2+o(1))H X^{-0.05}/L$ per cell. Indeed, after division by $u$, the length lies between the powers $0.60$ and $0.99$ of the rescaled left endpoint for large $X$.

It remains to show that terms with at least two primes above $U$ contribute $o(H/L)$. Write these primes in increasing order $q_1<q_2<\cdots$.

## 2. When the first large prime is at least $X/H$

Write $n=dpq$ using the two largest primes, with $p>q\ge q_1\ge X/H$. Use dyadic ranges $p\asymp P$, $q\asymp Q$ as in [Note 1](01-concentration.md). For fixed $d,P,Q$, the horizontal span of $pq$ is at most $H/d$ and the vertical span of $(p-1)(q-1)$ is at most $H/d+O(P)$, since the latter differs from the former by $1-p-q$. In fact $dP\le n/q\le2H$.

Now the grid of Note 1 with $K=\lfloor Q^{1/20}\rfloor$ visits $O(HK/(dP))$ cells. Its per-cell bound $O(P/K^{3/2})$ gives $O(H Q^{-1/40}/d)$ terms. Summing over $d$ and dyadic parameters costs $O(H L^3 U^{-1/40})=o(H/L)$.

## 3. A separated factor when $q_1<X/H$

Let $B=L^{16}$. If $q_2>B q_1$, take $s=q_1$ and $m=u$. If $q_2\le Bq_1$ and $q_3>B q_2$, take $s=q_2$ and $m=u q_1$. In the second case the third prime exists, since otherwise $n\le uB(X/H)^2<X$ for large $X$.

In either case $ms\le X^{o(1)}(X/H)^2$, so $ms\le H X^{-2\epsilon}$ for large $X$. All factors of $n/(ms)$ exceed $Bs$. Hence

$$
\rho(n)=\rho(m)(1-1/s)+O(L/(Bs)).
$$

Fix $m$ and $P\le s<2P$ dyadic. We have $P\le B X/H$. The vertical span of the points $(n,\varphi(n))$ in this group is at most $H+O(X/P)$, by comparison with $\rho(m)n$. Put $K=\lceil L^{40}\rceil$. A rectangular grid with horizontal width $H/K$ and vertical width $(H+X/P)/K$ visits $O(K)$ cells by monotonicity. Within any one cell $\rho(n)$ has span $O((H/X+1/P)/K)$. Consequently $\rho(m)(1-1/s)$ has span

$$
O\left(\frac{B}{PK}+\frac{L}{BP}\right)=O(L/(BP)).
$$

The derivative with respect to $s$ is $\gg1/(LP^2)$ since $\rho(m)\gg1/L$. The possible $s$ in this cell have reciprocal sum $O(P^{-1}+L^2/B)$ even counting all integers. For each $s$ the cell contains at most $2H/(Kms)$ multiples of $ms$. After summing over cells, $m\le2X$ and the dyadic ranges, the cost is

$$
O\left(H L^2(U^{-1}+L^2/B)\right)=o(H/L).
$$

## 4. Three factors close together

The remaining case has $q_2\le Bq_1$ and $q_3\le Bq_2$. For $q_1\le X^{1/10}$, their product is at most $B^3 X^{3/10}<H$. Counting multiples exactly as in Note 2, §4 costs $O(H(\log L)^3L^{-1.2})$.

For $X^{1/10}<q_1<X/H$ we need only the first two factors. For fixed $u,q_1,q_2$, the remaining cofactor runs through an interval of length

$$
Y=H/(u q_1q_2)\ge X^{2\epsilon}.
$$

It has no prime divisor $\le X^{1/10}$. The elementary upper-bound sieve below gives $O_\epsilon(Y/L)$ choices. The reciprocal sum over $q_1$ is $O(1)$ by the prime harmonic sum estimate, the sum over $q_1<q_2\le Bq_1$ is $O(\log L/L)$ by dyadic summation, and the sum over all $u\le\exp(L^{0.9})$ is $O(L^{0.9})$. This costs $O_\epsilon(H(\log L)L^{-1.1})$, as required.

For completeness, take $Z=X^{\epsilon/4}$. Set

$$
G=\sum_{d\le Z}\mu(d)^2/\varphi(d),\quad
y_d=\mu(d)/(G\varphi(d)),\quad
\lambda_d=d\sum_{m\le Z,\ d\mid m}\mu(m/d)y_m .
$$

Here $\mu$ is the Möbius function. Then $\lambda_1=1$, $|\lambda_d|\le d$ and $\sum_{d\le Z,\ m\mid d}\lambda_d/d=y_m$ by inversion. The rough cofactors contribute one each to the sum over the interval of $(\sum_{d\mid n,\ d\le Z}\lambda_d)^2$. Expanding and using $\gcd(d,e)=\sum_{m\mid d,\ m\mid e}\varphi(m)$ gives an upper bound

$$
Y\sum_{m\le Z}\varphi(m)y_m^2+O(Z^4)=Y/G+O(Z^4).
$$

We have $G\gg\log Z$ by the positive lower density of squarefree numbers and partial summation. The density bound itself follows by excluding multiples of squares and using $\sum_{j\ge2}1/j^2<1$. This proves the sieve estimate and completes the proof.
