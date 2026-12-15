# 26. A logarithmic saving for odd integers and the unrestricted reduction

An AI-assisted working proof, without formal verification. Let $\rho(n)=\varphi(n)/n$, and put
$$
\delta=\frac{\log 2}{2\log 3},\qquad s=\frac{29}{40},\qquad
G(t)=\frac{t^s}{(\log(et))^\delta}\quad(t\ge1),\qquad G(0)=0.
$$

**Theorem.** Uniformly for $2\le T\le X$,
$$
\#\{n\le X:n\text{ odd},\ |2\rho(n)-1|\le 1/T\}
\ll\frac{X}{\sqrt T(\log T)^\delta}. \tag{26.1}
$$

For the unrestricted strict maximum $f(N)$, with $L(b)$ the strict maximum on the integers $2^jp\le b$ for $j\ge1$ and $p$ odd prime, this gives
$$
0\le f(N)-\pi(N)-\max_{0\le b\le N}(L(b)-\pi(b))
\ll G(N). \tag{26.2}
$$
The maximum includes zero. The error in [Note 16](16-density.md) can likewise be replaced by $O_{r,M}(G(N))$. The term subtracted in (26.2) is still unknown at this scale.

The key point is that when an odd squarefree divisor has relatively few prime factors, some prime in it must be large compared with the product of the preceding primes. Removing that prime and the subsequent ones gives an auxiliary odd integer to which we can apply the original bound at a different scale.

## 1. A divisor and its multiplicity

Use the notation and estimates of [Note 11](11-odd.md). We use its original $X/\sqrt T$ estimate in the proof of (26.1). If $T>X$ the counted set is empty, since $2\varphi(n)-n$ is odd. We may assume $T$ sufficiently large. Put
$$
P=\log T,\qquad D_0=\sqrt T P^\delta.
$$
Write $b=\operatorname{rad}(n)$ and $K=K(n)$ for the largest number of distinct prime factors in any one interval $[2^j,2^{j+1})$. By (11.1) the contribution of $K>T^{1/16}$ is $O(X/T)$, since the factorial tail beats every fixed inverse power of $T$. We have $b\ge T$ by oddness and $\rho(b)=\rho(n)$.

For each remaining $K\ge1$ put $D=D_0 K^4\le T/4$. By the covering argument of Note 11 there is a divisor $d\mid b$ with
$$
D/(11K)\le d\le D.
$$
Indeed, while an initial product $h$ of primes of $b$ in increasing order is below $D$, its next prime $p$ satisfies $1/h\le 1/T+8K/p$, hence $p\le11Kh$. Thus the union of $[g,11Kg]$ for $g$ dividing the current product covers the interval from one up to $11K$ times that product, by induction.

Put $b=du$ and $n=bw$. For fixed $u$ the possible values of $\rho(d)$ lie in an interval of length at most $4/T$ since $\rho(u)\ge1/4$. Distinct squarefree integers have distinct ratios by cancellation of common primes and consideration of the largest remaining prime. Among odd squarefree $d$ with at least $i$ prime factors, these ratios have separation at least $2^i/D^2$, since $2^i$ divides each numerator before reduction. Consequently the number of choices at fixed $u$ is
$$
\ll 1+K^8 P^{2\delta}2^{-i}. \tag{26.3}
$$

We will show for every $Y\ge1$ that there are $O(Y)$ possible pairs $(u,d)$ with $u\le Y$, uniformly in $K$. This suffices. For each fixed $b$ the injection of Note 11, §1 sends $w$ to a positive integer $v\le w$ in a common set $\mathcal W_K$ with $\sum_{v\in\mathcal W_K}1/v\ll K$. Since $uv\le 11X/(D_0 K^3)$, sum the pair bound with $Y=11X/(v D_0 K^3)$ over $v$ with $Y\ge1$. Each pair determines $b$, so each $v$ gives at most one $w$ for that pair. The result is $O(X/(D_0K^2))$ for each $K$, summable as required.

## 2. Controlling growth of successive products

Write $d=p_1\cdots p_m$ with $p_1<\cdots<p_m$, and set $r_0=1$, $r_j=p_1\cdots p_j$. We have $m\ge1$ since $\log d\ge P/3$ for large $T$. Define
$$
A=\max_{0\le j<m}
\frac{\log p_{j+1}-2\log r_j}{K(j+1)^2}.
$$
For any $B\ge1$ with $A\le 2B$, the numbers $x_j=\log r_j$ obey
$$
x_{j+1}\le3x_j+2BK(j+1)^2,\qquad x_j\ll BK3^j. \tag{26.4}
$$
This follows by summing the convergent series $\sum_{j\ge0}(j+1)^2/3^j$. Hence
$$
2^m=(3^m)^{2\delta}\gg (P/(BK))^{2\delta}.
$$
Taking the least possible $m$ in the class in (26.3) gives the uniform bound at fixed $u$
$$
\#\{d:A\le2B\}\ll 1+K^8(BK)^{2\delta}. \tag{26.5}
$$

Fix a sufficiently large absolute constant $B_0$. First take $A\le B_0$. If $K(u)>K/2$, (11.1) bounds the number of such $u\le Y$ by $O(Y C^i/i!)$ for $i=\lfloor K/2\rfloor+1\ge2$ and absolute $C$. This absorbs the polynomial in $K$ in (26.5), using $B=B_0$. Bounded $K$ can always be handled by (26.5) directly.

If $K(u)\le K/2$, at least $l=\lceil K/2\rceil$ prime factors of $d$ lie in the same dyadic interval, so some consecutive $l$ of them have ratio of largest to smallest at most two. This improves the recurrence. If the first one is $p_{i+1}$, then
$$
x_{i+l}\le x_i+l(\log p_{i+1}+\log 2)
\ll B_0 K(l+1)3^i
$$
by (26.4) for $i$ and $i+1$. Iterate from this point using $(i+l+j+1)^2\le(l+1)^2(i+j+1)^2$. This gives
$$
\log d=x_m\ll B_0K(l+1)^2 3^{m-l}.
$$
Indeed the newly added terms after dividing by $3^{m-l}$ are bounded by a constant times $B_0 K(l+1)^2\sum_{j\ge0}(i+j+1)^2/3^{i+j}$. Thus
$$
2^m\gg 2^l\left(\frac P{B_0K(l+1)^2}\right)^{2\delta}.
$$
In (26.3) the factor $2^l$ absorbs all polynomial losses in $K$, leaving $O(1)$ choices per $u$. This completes the case $A\le B_0$.

## 3. A prime large relative to the preceding product

Group the remaining cases by $B<A\le2B$, $B=B_0 2^i$, $i\ge0$. Choose an index $j$ attaining the maximum. Then
$$
p_{j+1}>r_j^2\exp(BK(j+1)^2).
$$
Group $R\le r_j<2R$ dyadically from $R=1$. The odd number $z=ur_j\le 2YR$ satisfies
$$
|2\rho(z)-1|
\le 1/T+8K/p_{j+1}
\le 9K R^{-2}\exp(-BK(j+1)^2).
$$
Indeed removing the primes of $d/r_j$ from $b$ changes the ratio by at most $4K/p_{j+1}$ by summing reciprocals in dyadic intervals, and $p_{j+1}\le D<T$. Applying the old bound in Note 11 leaves at most
$$
O\left(Y\sqrt K \exp(-BK(j+1)^2/2)\right)
$$
choices of $z$ at this scale. Take $B_0$ large enough for the tolerance to be below $1/2$. If its reciprocal exceeds $2YR$, the count is zero by oddness.

By (26.4) the number of dyadic scales $R$ is $O(BK3^j)$. Each possible $z$ divides $b$, so $K(z)\le K$. Summing over dyadic prime intervals up to $2R$ gives at most $O(K\log(2R))$ candidate primes dividing $z$ in that range. As $r_j$ is a product of $j$ of them, we obtain the bound
$$
(C BK^2 3^j)^j
$$
for the number of possible $r_j$, including $j=0$. Each choice fixes $u=z/r_j$, and (26.5) bounds the number of $d$.

Combining the estimates, the number of pairs at given $B,j$ is
$$
\ll Y\sqrt K e^{-BK(j+1)^2/2}\,(BK3^j)
(C BK^2 3^j)^j(1+K^8(BK)^{2\delta})
\ll Y e^{-BK(j+1)^2/4}.
$$
For the last inequality the logarithm of all factors after removing $Y$ and the exponential is $O((j+1)\log(2BK)+(j+1)^2)$, absorbed uniformly on taking $B_0$ sufficiently large. Summing over $j$ and the dyadic $B$ gives $O(Y)$ as required. This proves (26.1).

## 4. The two applications

In [Note 13, §2](13-reduction.md) each intervening term in a very short gap with right endpoint in $[X,2X)$ is odd and satisfies $|2\rho(n)-1|\ll X^{-0.55}$. Apply (26.1) at $2X$ with $T=c X^{0.55}$ for a small fixed positive $c$. Since $1-0.55/2=s$, this costs $O(G(X))$ per dyadic range. The disjointness and the surviving leaf for each right endpoint are exactly as there. Intermediate gaps cost $O(X^{0.64})$ by taking $\nu=0.01$ in Note 13. Large gaps have no positive cost above a fixed threshold. The discards cost $O(N^{3/5})$ in total.

For the suffix in Note 13, §4 charge $O(G(t))$ directly if $t-b<G(t)$. Otherwise when $b\ge t/2$ the cells of width $t^{0.70}$ still work, since $G(t)/\log t\gg t^{0.70}$ with ratio tending to infinity. When $b<t/2$ use the same dyadic tiling as there. The later composite blocks contribute a lower-order error by Note 5. The logarithmic derivative of $G(t)$ with respect to $\log t$ lies between $s-\delta$ and $s$. Thus $G$ is increasing and
$$
2^{-s}G(t)\le G(t/2)\le 2^{-s+\delta}G(t)\quad(t\ge2).
$$
The dyadic bounds sum geometrically, proving (26.2).

For [Note 16](16-density.md) replace $t^s$ by $G(t)$ throughout the deletion rule and estimates. The very short gap count is uniform in all allowed deletion decisions since it uses only (26.1) and one surviving leaf. The inequalities above give $G(t/2)\ge G(t)/2$ at the two uses of the margin in (16.1). The total gap charge is at most $C_1G(x)$ with $C_1$ independent of the deletion coefficient $C_0$, which may thus be chosen sufficiently large. The short-block deletion count and $E_2(N)\le\sqrt N$ are lower order as before. This gives the claimed improvement for the density-one set.
