# 5. Where an excess can occur

The estimates here concern the **unrestricted strict question**. The inputs are [the lattice argument](01-concentration.md), [the density lemma](02-local.md), the lower bound of [Baker, Harman and Pintz, p. 562](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=31) and [Järviniemi, Theorem 3.2](https://arxiv.org/pdf/2212.10965#page=11).

## 1. Exact accounting

For $N\ge2$ we may replace a selected $1$ by $2$ since the two totients agree and they cannot both occur. Split a chain at its selected primes. Each nonempty block of consecutive selected composites $c_1<\cdots<c_k$ has data

$$
a=\varphi(c_1),\qquad x=c_k,\qquad h=x-a,\qquad
w=k-\big(\pi(x)-\pi(a)\big).
$$

Here $a\ge2$. Every preceding selected prime $p$ has $p-1<a$, so $p\le a$. Every following selected prime exceeds $x$. Hence all primes in $(a,x]$ are omitted, and even the **closed** intervals $[a,x]$ of distinct blocks are disjoint. Consequently the chain's excess over $\pi(N)$ is at most the sum of the positive weights. Conversely, given such composite chains with pairwise disjoint closed intervals, take them all and insert every prime outside their half-open intervals $(a,x]$. This works in the natural order because the totients in each block range from $a$ to strictly below $x$. Thus the maximum excess equals the maximum total weight of such a collection, allowing the empty collection.

We will prove two statements, with absolute but unspecified lower cutoffs.

1. A block ending at sufficiently large $x$ and satisfying $x^{0.525}\le h\le x/2$ has **negative** weight.
2. The sum of positive weights from blocks with $h<x^{0.525}$ in any one chain up to $N$ is $O_\varepsilon(N^{73/150+\varepsilon})$ for every $\varepsilon>0$. At large $x$ these blocks consist only of products of two primes, with multiplicity allowed.

These leave open the large blocks $h>x/2$, the possibility of even one short positive block, and bounded initial cases.

## 2. A localized lattice estimate

Every prime factor $s$ of a term $n$ in the block satisfies

$$
n/s\le n-\varphi(n)\le h.
$$

In particular $h\ge\sqrt x$ by applying this at $x$ to a smallest prime factor. Suppose $h\le x/2$ and put $Y=x/(2h)$. All prime factors of the terms exceed $Y$ since $n>a\ge x/2$.

First count terms not divisible by a prime square. Write $n=dpq$, $p>q$ the two largest primes, with $p\in[P,2P), q\in[Q,2Q)$ dyadic. In particular $Q>Y/2$. For fixed $d,P,Q$ consider the same coordinates and grid as in Note 1. Both $n$ and $\varphi(n)$ lie in $[a,x]$, and $\rho(d)\ge\rho(n)\ge1/2$. Thus the coordinate spans of $n/d$ and $\varphi(n)/\varphi(d)$ are at most $2h/d$. We visit at most

$$
O(1+hK/(dP))=O(hK/(dP))
$$

squares, since $h\ge n/q=dp\ge dP$. The per-square estimate $O(P/K^{3/2})$ from Note 1 is unchanged. Summing first over $d$ with $\sum_{d\le x}1/d\ll\log x$, then over the two dyadic ranges, bounds the squarefree contribution by

$$
\ll h Y^{-1/40}(\log x)^3.
$$

Here and below take $Y$ large. For a term $n=s^2m$ with $s$ prime and $m>1$, a prime dividing $m$ gives $s^2\le h$. Counting all multiples of such squares costs at most $\sum_{Y<s\le\sqrt h}(h/s^2+1)\ll h/Y+\sqrt h$. Squares themselves contribute $O(1+h/\sqrt x)$. This proves

$$
k\ll hY^{-1/40}(\log x)^3+h/Y+\sqrt h+1+h/\sqrt x. \tag{1}
$$

## 3. Intermediate lengths

Put $\kappa=10^{-5}$. When $x^{1-\kappa/2}\le h\le x/2$, the block contains no element of $\mathcal D$, since its totient would be strictly below $x/2$. Apply the third row of the table in [Note 3](03-envelope.md) to this chain, charging deletions back. We get

$$
k\le 0.6(\pi(x)-\pi(a))+O(x^{1-\kappa}).
$$

For $x^{0.525}\le h<x^{1-\kappa/2}$, estimate (1) gives $k=o(h/\log x)$ since $Y\ge x^{\kappa/2}/2$. In both cases $\pi(x)-\pi(a)\gg h/\log x$. Indeed Baker, Harman and Pintz give a lower bound of $0.09t^{0.525}/\log t$ on $(t,t+t^{0.525}]$ for large $t$. Starting at $a$ one can fit at least $\lfloor h/x^{0.525}\rfloor$ consecutive intervals of this form. Thus the weight is negative throughout the asserted range.

## 4. Short lengths

If $h<x^{0.525}$, every prime factor exceeds $x^{0.475}/2$ and the product of three of them would exceed $x$ for large $x$. Therefore $d=1$ for the squarefree terms and the others are prime squares. The preceding lattice argument already suffices to get an exponent smaller than $0.57$. We sharpen it using a classical fractional-part estimate.

Put $W=x^{1/3}$, $\delta=x^{-1/12}$. For the nonsquares write $n=pq$, $p>q$, with dyadic parameters $P\ge Q$ as before, so $PQ\asymp x$ and $Q\gg x^{0.475}$. Use a grid of side $W$ in $u=pq$, $v=(p-1)(q-1)$, now with cells open on the left and closed on the right. There are $O(h/W)$ visited cells because the two coordinates are nondecreasing and both lie in $[a,x]$.

If two points in the same cell have $q\ge q'$, put $s=p+q=u-v+1$ and similarly $s'$ for the other point. Then

$$
(p-q')(q-q')=u-u'-q'(s-s')\ll QW.
$$

For $P\ge4Q$ this gives $q-q'\ll QW/P\ll Q\delta$. For $P<4Q$ we have $Q\asymp\sqrt x$ and $p-q'\ge q-q'$, hence $q-q'\ll\sqrt{QW}\ll Q\delta$ as well.

For a nonempty cell with $t<u\le t+W$, cover its integer $q$ coordinates by $(A,B]$ with $A$ one below the minimum and $B$ the maximum. Then $A,B\asymp Q$, $B-A\ll Q\delta$, and the number of points is bounded by

$$
\sum_{A<q\le B}\left(\left\lfloor\frac{t+W}{q}\right\rfloor-
\left\lfloor\frac{t}{q}\right\rfloor\right).
$$

The main term is $O(W\delta)$. For each endpoint $T=t,t+W$ apply [van der Corput's sawtooth bound, Laugesen–Liu, Appendix A, Theorem 18](https://archive.ymsc.tsinghua.edu.cn/pacm_download/116/10564-ARKIV-2018-0056-0001-a008.pdf#page=33) to $F(z)=T/z$. Its second derivative is positive, monotone and comparable to $P/Q^2$ throughout this interval. Writing $\psi(y)=y-\lfloor y\rfloor-1/2$, the two rounding errors are bounded separately by

$$
\left|\sum_{A<q\le B}\psi(F(q))\right|\ll (B-A)(P/Q^2)^{1/3}+Q/\sqrt P+1
\ll \delta(PQ)^{1/3}+Q/\sqrt P+1\ll x^{1/4}.
$$

The main term $W\delta$ has this same size. Thus counting cells and ranges and adding the $O(1+h/\sqrt x)$ squares gives

$$
k\ll (h/W)x^{1/4}(\log x)^2+1+h/\sqrt x
\ll h x^{-1/12}(\log x)^2.
$$

A positive weight forces $\pi(x)-\pi(a)<k=o(h/\log x)$ uniformly. Fix endpoints $X\le x<2X$. Inside each such closed interval $[a,x]$ pack disjoint closed windows $[t,t+\sqrt t]$ with integer starts, beginning at $t=a$ and continuing at $\lfloor t+\sqrt t\rfloor+1$ while they fit. The first fits since $h\ge\sqrt x$, and the greedy packing gives $\gg h/\sqrt X$ windows. Each has $t\in[X/2,2X]$.

At least half of these windows have $\pi(t+\sqrt t)-\pi(t)\le c\sqrt X/\log X$ for any sufficiently small fixed $c>0$ once $X$ is large. Otherwise summing over the disjoint windows contradicts the preceding little-oh estimate. Choose $c$ small enough for Järviniemi's Theorem 3.2 with exponent $1/2$, applied separately to starts in $[X/2,X]$ and $[X,2X]$. The windows from different blocks of this chain are disjoint too. The total number of these sparse windows is $O_\nu(X^{0.07+\nu})$ for any $\nu>0$. Hence $\sum h\ll_\nu X^{0.57+\nu}$ over these positive blocks. Multiplication by $X^{-1/12}(\log X)^2$ and dyadic summation give the asserted exponent

$$
0.57-1/12=73/150.
$$

The disjointness is essential. This argument does not count every possible bad block in isolation.
