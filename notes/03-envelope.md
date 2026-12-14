# 3. A reduction to powers of two times primes

Let $f(N)$ be the longest strictly totient-increasing chain in $[1,N]$ and $\pi(N)$ the number of primes up to $N$. Put $\mathcal D=\{2^j p:j\ge1,\ p\text{ an odd prime}\}$. Let $L(y)$ be the longest strict chain in $\mathcal D\cap[1,y]$, with $L(0)=0$. Define

$$
E(N)=\max_{0\le b\le N}\big(L(b)-\pi(b)\big)
$$

over integer $b$. The maximum includes zero.

**Theorem (working proof).** With $\kappa=10^{-5}$, for every integer $N\ge2$,

$$
0\le f(N)-\pi(N)-E(N)\ll N^{1-\kappa}.
$$

In particular, unconditionally,

$$
0\le f(N)-\pi(N)\le (2\log 2+o(1))\,N/\log^2 N.
$$

The error in the first assertion is smaller than $N/\log^A N$ for each fixed $A$. Its exponent is very close to one, so this is an asymptotic result. It gives no usable finite cutoff for exact equality. [Tao's paper](https://doi.org/10.1007/s44007-024-00115-z) supplies the earlier asymptotic estimate, the ratio argument and the motivation for considering $\mathcal D$, especially in §4.2.

## 1. An exact count inside the exceptional family

For $n=2^j p\in\mathcal D$, associate the interval

$$
J_n=(2\varphi(n),n]=(2^j(p-1),2^j p].
$$

These are aligned dyadic intervals, so any two are disjoint or nested. Their right endpoints are distinct. A strict chain is exactly a disjoint collection, since containment reverses the order of the left endpoints or makes them equal. Call an interval a leaf if it contains no other member of the family. Every interval contains a leaf by descending length. All proper descendants have strictly smaller right endpoint. Thus $L(y)$ counts the leaves ending by $y$, even when leaf status is defined using the entire infinite family. Equivalently,

$$
L(y)=\sum_{\substack{j\ge1,\ p\ \mathrm{odd\ prime}\\2^jp\le y}}
\mathbf 1\!\left\{
\text{no odd prime in }(2^d(p-1),2^dp)\ \text{for each }1\le d<j
\right\}.
$$

Indeed a shorter interval inside $J_n$ has length $2^{j-d}$ and endpoint $2^{j-d}q$. For an interval $(u,v]$, any disjoint collection ending there has size at most $L(v)-L(u)+1$. Only one chosen interval can straddle $u$ and all others contain distinct leaves ending in $(u,v]$.

For the lower bound in the theorem, take a longest $\mathcal D$ chain through the cutoff $b$ and append all primes greater than $b$ through $N$. For each such prime $q$, $\varphi(q)=q-1\ge b$, whereas $\varphi(n)<b$ for the preceding composites. Maximizing over $b$ gives the result.

## 2. Comparing local counts

On $(X,2X]$ write $W=X^{0.98}$ and $\ell=\log X$. For every full interval $I=(t,t+W]$ in this range,

$$
\pi(t+W)-\pi(t)=(1+o(1))W/\ell,\qquad
L(t+W)-L(t)\ge(31/32-o(1))W/\ell.
$$

The first estimate and the corresponding estimates for $2^j p$ in the first five layers follow as in [Note 2](02-local.md) from [Guth–Maynard, Corollary 1.3](https://arxiv.org/pdf/2405.20552#page=2). A nonleaf among these five layers requires two primes $p$ and $2^d p-a$ with fixed $1\le d\le4$, $1\le a<2^d$ and $a$ odd. There are $O(W/\ell^2)$ such pairs for each choice by the upper-bound sieve for two linear forms, e.g. [Ford, Theorem 2.5](https://ford126.web.illinois.edu/sieve2023.pdf#page=19). Translate the variable to an interval starting at one. The determinant and the numbers of excluded residue classes are unchanged, so the bound is uniform in the translate. These forms are primitive and admissible. The count follows from $\sum_{j=1}^5 2^{-j}=31/32$. In particular $L(y)\ge (0.9+o(1))\pi(y)$ for large $y$, by summing intervals dyadically or counting the five layers up to $y$ directly.

Restrict any one strict chain on $[1,N]$ to each dyadic range $(X,2X]$ up to $N$, starting at $X=N/2$ and halving. Apply the deletions of Note 2 on each range. Discard a bounded initial segment where the estimates are unavailable. Total deletions are $O(N^{1-\kappa})$. All subsequent references to selected elements concern the remaining chain.

For any interval $(u,v]\subseteq[0,N]$, let $C(u,v)$ count its selected elements. We have the following three bounds, each with an additive error $O(N^{1-\kappa})$, uniform in $u,v$.

| Excluded among selected terms in $(u,v]$ | Upper bound before adding the error |
| --- | --- |
| Primes | $L(v)-L(u)$ |
| Members of $\mathcal D$ | $\pi(v)-\pi(u)$ |
| Both | $0.6(\pi(v)-\pi(u))$ |

To see this, on a full interval the sparse case of Note 2 costs at most $0.55 W/\ell$, which fits each applicable bound. A pure prime interval is counted directly. A pure $\mathcal D$ interval costs at most its leaf count plus one. The extra ones total $O(1+N^{0.02})$, and partial intervals at the cut points cost $O(1+N^{0.98})$. All budgets are nonnegative and additive, so omitted intervals cause no problem.

## 3. The last selected member of the family

Take the original chain to have length $f(N)$. Let $b$ be the last selected member of $\mathcal D$, or zero if none occurs. If $b>0$, let $a$ be the last selected prime before $b$, again using zero if absent. Set $a=0$ when $b=0$. If $a>0$, strict increase gives $a-1<\varphi(b)$, so $a\le\varphi(b)< b/2$. There is no selected member of $\mathcal D$ in $(a,2a]$ because its totient would be at most $a-1$. There are also no selected primes there by the choice of $a$.

By [Tao, Theorem 1.1](https://arxiv.org/abs/2309.02325) we have $f(a)\le(1+o(1))\pi(a)$ as $a$ grows. Define $f(0)=0$. The third row of the table and the prime number theorem give

$$
C(0,2a)\le f(a)+0.6(\pi(2a)-\pi(a))+O(N^{1-\kappa})
\le L(2a)+O(N^{1-\kappa}).
$$

Indeed the two main terms sum to at most $(1.6+o(1))\pi(a)$, while $L(2a)\ge(1.8+o(1))\pi(a)$. Bounded $a$ costs a constant. Now use the first row on $(2a,b]$ and the second on $(b,N]$. Restoring all deletions gives

$$
f(N)\le L(b)+\pi(N)-\pi(b)+O(N^{1-\kappa}).
$$

This proves the first assertion.

## 4. A second-order bound

Write $D(y)=\#(\mathcal D\cap[1,y])$. We have $L(y)\le D(y)$ and

$$
D(y)=\sum_{1\le j\le\log_2 y}\pi(y/2^j)+O(\log(2y))
=\pi(y)+(2\log 2+o(1))y/\log^2 y.
$$

For the expansion use $\pi(t)=t/\log t+t/\log^2t+O(t/\log^3t)$ up to $j\le(\log_2 y)/2$. The tail is $O(\sqrt y)$, the linear term uses $\sum_{j\ge1}j/2^j=2$, and the quadratic remainder is summable since $\sum_{j\ge1}j^2/2^j=6$. This expansion also appears in the construction in Tao §4.2 with a cutoff. Taking the maximum over $y\le N$ preserves the upper bound since $y/\log^2 y$ is eventually increasing, and bounded $y$ costs $O(1)$. This proves the second assertion.

## 5. The same second-order upper bound allowing ties

Let $M(N)$ denote the longest chain with nondecreasing totients. The argument yields

$$
M(N)\le D(N)+O(N^{1-\kappa})\le\pi(N)+(2\log 2+o(1))N/\log^2 N.
$$

Indeed Note 2 permits ties. In a full cell $(t,t+W]$ put $u=\log t$ and $J=\lfloor 3\log_2 u\rfloor$. Counting just the first $J$ layers of $\mathcal D$ by the same short-interval prime number theorem as above gives, in units of $W/u$,

$$
\sum_{j=1}^J\frac{2^{-j}}{1-j(\log 2)/u}+o(u^{-2})
=1+\frac{2\log 2}{u}+O(u^{-2}).
$$

All lengths $W/2^j$ here are within the range of the cited corollary. The expansion uses $2^{-J}=O(u^{-3})$ and the two finite moments in Section 4. Thus the local count of all $\mathcal D$ terms exceeds the local prime count, which is $1+o(u^{-2})$ in the same units. This pays for every case of Note 2, including a pure $\mathcal D$ interval by direct counting. Summing full cells and charging the deletions proves the assertion. Only the strict problem uses the leaf formula.

## 6. What remains

Even if the maximum $E(N)$ were identically zero, the error term could hide an excess of one. For example, a prime $p$ with no prime in $(p^2-p,p^2)$ would allow the primes through $p^2-p$ followed by $p^2$. Such a gap would produce a counterexample at $p^2$, consistent with both estimates above. This prime-gap obstruction is already discussed in [Tao, §4.1](https://arxiv.org/abs/2309.02325).
