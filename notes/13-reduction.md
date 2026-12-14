# 13. The dyadic reduction with error exponent 29/40

Use the notation of [Note 3](03-envelope.md). In particular $\mathcal D$ consists of $2^j p$ with $j\ge1$ and $p$ an odd prime, $L(x)$ counts the leaves ending through $x$, and $E(N)=\max_{0\le b\le N}(L(b)-\pi(b))$.

**Theorem (working proof).** For all $N\ge2$ the unrestricted strict maximum satisfies

$$
0\le f(N)-\pi(N)-E(N)\ll N^{29/40}.
$$

The exponent $29/40=0.725$ replaces $1-10^{-5}$ in the first estimate of Note 3. It bounds the error after subtracting $E(N)$. An upper bound of this size for $E(N)$ itself is unknown. In particular this theorem alone does not improve the second-order coefficient $2\log 2$.

The lower bound is the concatenation argument in Note 3. For the upper bound we will compare the part of the chain leading up to a selected dyadic term with the leaves, charging most intervening composites to actual gaps between the selected dyadic intervals. We use the [odd-integer estimates](11-odd.md), [horizontal interval estimate](12-horizontal.md) and the two scales in [Järviniemi, Theorem 3.2](https://arxiv.org/pdf/2212.10965#page=11).

## 1. The prefix and the gaps

Start with any strict chain in $[1,N]$. Replace $1$ by $2$ if needed and discard powers of two greater than $2$. Discard also any $d=2^j p\in\mathcal D$ with $2^j>d^{2/5}$. On a dyadic range $X\le d<2X$ this costs $O(X^{3/5})$ even counting all multiples of powers $2^j>X^{2/5}$. All discards together cost $O(N^{3/5})$.

Suppose there is a last remaining selected dyadic term $b$. Write $p_0$ for the last selected prime preceding $b$, or zero if there is none. If $p_0>0$ then $2p_0\le2\varphi(b)<b$. There are neither primes nor dyadic terms selected in $(p_0,2p_0]$, because a dyadic term $d$ there would have $\varphi(d)<p_0$. The part through $2p_0$ has size at most

$$
f(p_0)+(1/2+o(1))p_0/\log p_0\le L(2p_0)+O(1)
$$

by [Tao's asymptotic upper bound](https://arxiv.org/abs/2309.02325), Note 12 and $L(2p_0)\sim\pi(2p_0)$ from [Note 8, §1](08-deletions.md). This comparison is for large $p_0$, with bounded cases absorbed into the absolute constant. For $p_0=0$ the prefix is empty.

List the selected dyadic terms in $(2p_0,b]$ in order, putting the artificial endpoint $2p_0$ first. For each consecutive pair write $y<x$ for its endpoints, $h=x-y$ and $k$ for the number of selected terms strictly between them. These $k$ terms are composites outside $\mathcal D$. The selected dyadic interval $(2\varphi(x),x]$ lies in $(y,x]$: this follows from disjointness for a genuine pair and from the choice of $p_0$ for the first pair. It contains at least one leaf. Thus

$$
L(x)-L(y)\ge1.
$$

For an intervening term $n$ we have $y<n<x$ and

$$
y-x^{2/5}\le 2\varphi(n)<x,\qquad
|2\varphi(n)-n|\le h+x^{2/5}. \tag{13.1}
$$

Indeed a genuine left endpoint has $2\varphi(y)\ge y-y^{2/5}$. For the artificial one use $2\varphi(n)\ge2p_0$.

We claim that over all these gaps

$$
\sum \max\{0,k+1-L(x)+L(y)\}\ll N^{29/40}. \tag{13.2}
$$

The sum telescopes after dropping the positive parts, so this will bound the prefix through $b$ by $L(b)+O(N^{29/40})$.

## 2. Very short gaps

Work in a dyadic range $X\le x<2X$ of right endpoints, with $X$ large. If $h\le 10x^{0.45}$ then every intervening $n$ is comparable to $X$ and has $|2\varphi(n)/n-1|\ll X^{-0.55}$.

An even intervening term would be $n=2^j m$ with $m$ odd and composite. For its least prime factor $q\le\sqrt m$,

$$
n-2\varphi(n)=2^j(m-\varphi(m))\ge n/q\ge\sqrt n.
$$

This is impossible for large $X$ by (13.1). The global bound of Note 11 with $T=cX^{0.55}$ for a sufficiently small absolute $c>0$ therefore bounds the total number of intervening terms in these gaps by

$$
O(X^{1-0.55/2})=O(X^{29/40}).
$$

The gaps are disjoint, and each right endpoint is already paid for by a leaf.

## 3. Intermediate gaps

Suppose $10x^{0.45}<h<x^{0.99}$. We first prove uniformly that

$$
k=o(h/\log x). \tag{13.3}
$$

By (13.1) the odd terms here satisfy $|2\varphi(n)/n-1|\ll x^{-0.01}$. Apply the local estimate of Note 11 with $\sigma=0.45$, $\delta=0.009$ and $A=2$.

For even $n=2^j m$ as above, every prime $q\mid m$ satisfies $n/q\le n-2\varphi(n)\le2h$. In particular $q\ge Y=x/(4h)$ for large $x$. Fix $j$ and put $H=2h/2^j$. The numbers $m$ lie in an interval of length at most $H$ and their totients in an interval of length at most $H$, since $2\varphi(n)=2^j\varphi(m)$. Also $m/q\le H$ for every such $q$. In particular if the class occurs then $H\ge\sqrt m\ge Y$.

Here are details of the localized count, adapting [Note 5, §2](05-short-blocks.md).

* For squarefree $m=dpq$ with $p>q$ the two largest primes, we have $\rho(d)\ge\rho(m)\ge1/2$ by (13.1) for large $x$. Hence $pq$ and $(p-1)(q-1)$ have spans at most $2H/d$. In dyadic ranges with lower ends $P,Q$ for $p,q$, one has $H\ge dp\ge dP$ and $Q\ge Y/2$. The grid in [Note 1](01-concentration.md) visits $O(HK/(dP))$ cells for $K=\lfloor Q^{1/20}\rfloor$. The per-cell estimate $O(P/K^{3/2})$ gives $O(HY^{-1/40}(\log x)^3)$ after summation over $d,P,Q$.
* For $m=s^2v$, $s$ prime and $v>1$, a prime dividing $v$ shows $s^2\le H$. Counting multiples costs $O(H/Y+\sqrt H)$. Squares of primes at least $Y$ cost $O(1+H/Y)$ by their spacing.

Since $H\ge Y\ge x^{0.01}/4$ in each nonempty class and $\sum_{j\ge1}2h/2^j=2h$, these bounds prove (13.3).

Every $2p$ with $p$ an odd prime is a leaf. A positive summand in (13.2) thus requires

$$
\pi(x/2)-\pi(y/2)\le k=o(h/\log x).
$$

Pack disjoint closed windows $[t,t+t^{0.45}]$ inside $[y/2,x/2]$ with integer starts, from left to right, starting at $\lceil y/2\rceil$ and continuing at $\lfloor t+t^{0.45}\rfloor+1$. The choice of the lower cutoff on $h$ ensures $\gg h/X^{0.45}$ such windows. At least half have prime counts below the threshold of Järviniemi's Theorem 3.2 for large $X$, since otherwise their counts contradict (13.3). Across different gaps the enclosing closed intervals may share an endpoint. Separate alternate gaps, in increasing order, into two classes to ensure disjointness. The starts are in $[X/4,X]$, covered by two dyadic ranges. The theorem gives $O_\nu(X^{0.18+\nu})$ such sparse windows, so the sum of lengths $h$ of gaps with a positive summand is $O_\nu(X^{0.63+\nu})$. This fits (13.2), for example with $\nu=0.01$.

## 4. Large gaps and the remaining suffix

If $h\ge x^{0.99}$, partition $(y,x]$ by the ranges $(Z,2Z]$ starting at $Z=x/2$ and halving. Use full cells of length $Z^{0.9}$, charging a total $O(x^{0.9})$ for partial cells and an initial bounded segment. Each large full cell contains at most $0.6 Z^{0.9}/\log Z$ intervening terms by Note 12. Its leaf count exceeds $0.9 Z^{0.9}/\log Z$ by the first-five-layer argument of Note 3, §2 with this cell length. The same prime number theorem and upper-bound sieves apply. Since the full cells cover length at least $h-O(x^{0.9})$, their margins absorb the boundary cost and the right endpoint. Thus these gaps make no contribution for large $x$. Summing over dyadic ranges establishes (13.2).

Let $t$ be one less than the first selected prime after $b$, or $N$ if there is none. If there is no selected dyadic term anywhere set $b=0$, with the same definition of $t$. In $(b,t]$ there are only composites outside $\mathcal D$. If $t-b<t^{29/40}$ their count costs $O(N^{29/40})$. If $t-b\ge t^{29/40}$ and $b\ge t/2$, Note 12 and the short-interval prime number theorem bound their count by $\pi(t)-\pi(b)+O(1)$. Here one can tile by cells of length $t^{0.70}$, charging one partial cell against the margin on the full ones. If $b<t/2$, use the dyadic tiling in the preceding paragraph with prime counts in place of leaves. Bounded $t$ costs $O(1)$.

If $t<N$ the rest starts with the prime $t+1$. Apply the block accounting of Note 5 to this suffix. Every composite block there has $a\ge t+1$, so its omitted primes are all inside the suffix. A block with $x-a>x/2$ has strictly negative weight for large $x$ by the third row of Note 3 since it has neither primes nor dyadic terms. The other blocks contribute at most $O_\varepsilon(N^{73/150+\varepsilon})$ in total positive weight by Note 5. Consequently the suffix after $b$ has length at most $\pi(N)-\pi(b)+O(N^{29/40})$. Including the prefix and restoring the discarded terms proves the theorem.
