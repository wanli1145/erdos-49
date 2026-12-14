# 16. Retaining every prime square on a set of density one

Let $f$ denote the unrestricted strict maximum, $f_A$ its restriction to a set $A$, and

$$
E_2(N)=\#\{p\le\sqrt N:\ p\text{ prime},\ \pi(p^2)=\pi(p^2-p)\}.
$$

**Theorem (working proof).** Let $M\ge4$ be a fixed square through which the original equality holds at every cutoff from $2$ onwards. We may always take $M=4$. For any fixed integer $r\ge1$ there is a single set $A$ of natural density one containing $[1,M]$, every prime and every prime square, such that for all $N\ge2$

$$
f_A(N)=\pi(N)+E_2(N).
$$

If $S$ is its complement, writing $S(N)=\#(S\cap[1,N])$, we have

$$
0\le S(N)-\big(f(N)-\pi(N)-E_2(N)\big)\ll_{r,M} N^{29/40}.
$$

Apart from a finite initial segment, all deletions are either from the single layer $2^r p$ with $p$ an odd prime or products $n=pq$ of distinct primes with $n^{0.475}<p<q$. The latter cost $O_{\varepsilon,r,M}(N^{0.57+\varepsilon})$. In particular, also removing the empty-window squares gives the conclusion of [Note 8](08-deletions.md) with the smaller additive error $O_{r,M}(N^{29/40})$ and exact maximum $\pi(N)$. No empty-window square is at most $M$, by [Note 4](04-exact.md).

Thus on this set of density one the exact question is equivalent to the prime-square window condition. We have no proof that all the windows contain primes, or that the omitted integers can simply be restored. The construction has an ineffective initial cutoff and depends on the analytic arguments of the preceding notes.

## 1. Surviving dyadic leaves

Use the family $\mathcal D$, leaf count $L$ and running excess $E$ of [Note 3](03-envelope.md). Keep the protected leaves and use the eligible endpoints of Note 8, §1, including its alternating marking in layer $r$. Put $s=29/40$. For a fixed $C_0>0$ delete an eligible endpoint $t>M$ if the number of previous deletions is less than $E(t)+C_0 t^s$. Call this deletion set $R$. All comparisons in this section and the next concern **only** deletion of $R$. Its members are never squares. We have

$$
R(t)\le E(t)+C_0t^s+1=o(\pi(t)),\qquad L_*(t)=L(t)-R(t)\sim\pi(t),
$$

where $L_*$ counts surviving leaves. Every surviving dyadic interval contains one, by the protection rule.

We record the change of scale needed in Note 8, §§1–2. Use full cells of length $W=X^{0.70}$ inside $(X,2X]$. The uniform short-interval prime number theorem used in [Note 12](12-horizontal.md) still applies after division by $2^j\le(\log X)^3$. Larger layers cost $O(W/\log^3 X+\log X)$ by counting integers. For the leaf lower bound first take finitely many layers and apply the same fixed-pair upper-bound sieves as in Note 3, §2. The sieve loss is $O_m(W/\log^2 X)$ for the first $m$ layers. Letting $m$ tend to infinity gives the same cell estimates as in Note 8. In units of $W/\log X$ the total dyadic count, leaf count and eligible count are respectively $1+o(1),1+o(1),\alpha+o(1)$ with $\alpha=2^{-r-1}$. This holds also with $W=X^{0.9}$.

Thus each such cell retains at least $0.7W/\log X$ leaves, independently of $C_0$. Since $R(t)=o(\pi(t))$ there is a last kept eligible point $v$ in $(t/2,t]$ for large $t$. There $L_*(v)\le\pi(v)-C_0v^s$. Every subsequent eligible point through $t$ was deleted. On each full cell there, surviving leaves therefore have coefficient $1-\alpha+o(1)$, below that for primes. Charging the two end pieces trivially gives

$$
L_*(t)\le\pi(t)-(C_0/2)t^s+O(t^{0.70}). \tag{16.1}
$$

## 2. Excluding positive long blocks

Consider a strict composite block as in [Note 5](05-short-blocks.md) with first totient $a$, final term $x$, length $k$ and $a<x/2$. We show that, with one fixed choice of $C_0$, its weight $\pi(a)+k-\pi(x)$ is negative for all sufficiently large $x$.

As in [Note 13](13-reduction.md), discard pure powers of two and dyadic terms $d=2^jp$ with $2^j>d^{2/5}$, costing $O(x^{3/5})$. If there is no remaining selected dyadic term, Note 12 on $(a,x]$ gives at most $0.6(\pi(x)-\pi(a))+O(x^{0.9})$ terms by dyadic tiling, which suffices. Otherwise let $b$ be the last such term. Necessarily $2a<b$. Through $2a$ there are no selected dyadic terms after the discards. By Note 12 and $L_*(t)\sim\pi(t)$,

$$
\pi(a)+\#\{\text{remaining selected terms through }2a\}
\le \pi(a)+(1/2+o(1))a/\log a
\le L_*(2a)+O_{C_0,r,M}(1).
$$

For bounded $a$ only the final comparison is needed. Between $2a$ and $b$ use the gap proof of Note 13, §§1–4, with $L_*$ in place of $L$. Here are the checks for this substitution.

* The artificial left endpoint is $2a$. All intervening totients are at least $a$, so (13.1) holds. Each selected dyadic interval contains a surviving leaf with endpoint inside the corresponding gap.
* The very short gap bound only used one such leaf. For intermediate gaps $(y,z]$, if there are $l$ intervening terms and a positive charge, then $L_*(z)-L_*(y)\le l$. At least half the layer $2p$ survives up to rounding in every interval of odd primes, even if $r=1$. Consequently $(\pi(z/2)-\pi(y/2))/2-1\le l$. This still gives $o((z-y)/\log z)$ primes in the halved interval. The same disjoint-window estimate applies.
* For large gaps the surviving cell coefficient $0.7$ still exceeds the sparse upper bound $0.6$. The difference absorbs all boundary costs for sufficiently large gaps.

The resulting charge is at most $C_1 x^s$ with $C_1$ independent of $C_0$, since these three comparisons are uniform over all eligible deletion decisions. Thus the part through $b$, including the cost $\pi(a)$, is bounded by $L_*(b)+C_1 x^s+O_{C_0,r,M}(1)$.

After $b$ there are only terms outside $\mathcal D$. If $b<x/2$, the same tiling as in the no-dyadic case bounds their count by $0.6(\pi(x)-\pi(b))+O(x^{0.9})$. Since $L_*(b)-\pi(b)$ is bounded above by (16.1), the prime margin absorbs the errors. If $b\ge x/2$, Note 13, §4 bounds this suffix by $\pi(x)-\pi(b)+O(x^s)$ with an absolute constant. Now (16.1) contributes at most $-C_0 x^s/4+O(x^{0.70})$ to the weight. Fix $C_0$ large enough to dominate the coefficients of $x^s$, all independent of $C_0$. This proves the asserted strict loss.

## 3. Short blocks and the finite prefix

Choose a fixed $B\ge2M$ large enough for Section 2 and Note 5 to exclude nonnegative weights when $x>B$ and $x-a\ge x^{0.525}$. For every original block with $x>B$, $x-a<x^{0.525}$ and nonnegative weight, delete **all its terms except prime squares**. Call the union of these deletions $U$. Each such term $n$ exceeds $x/2>M$ and is a semiprime by Note 5. Also $\varphi(n)\ge a>x-x^{0.525}\ge n-n^{0.525}$, giving the claimed lower bound for its least prime factor.

The covering in Note 8, §4 bounds the union of these intervals as well. For each endpoint take a longest witnessing interval, containing all the other ones with that endpoint. In a dyadic range $[X,2X)$ select disjoint intervals in decreasing length order. Their concentric triples cover the union. Their lengths sum to $O_\varepsilon(X^{0.57+\varepsilon})$ by that section, so the number of integers covered satisfies the same bound. A deleted integer through $N$ has witness endpoint below $2N$. Summing dyadically bounds $U(N)$.

Finally remove the composites in $(M,B]$ other than prime squares. All deletions preserve the exclusions already proved for blocks in the complement of $R$. A nonnegative block ending above $B$ now consists solely of prime squares. Its weight is at most the number of its empty windows, since nonempty windows are disjoint and inside the block interval.

For a block ending at or below $B$, the terms through $M$, if any, contribute nonpositive weight on their own interval by the hypothesis on $M$. Each later composite is a prime square $p^2>M$ with $p^2-p>M$ since $M$ is square. Thus its window is disjoint from the early interval, and the same bound by empty windows applies. By Note 5 the block intervals in any chain are disjoint. This proves $f_A(N)\le\pi(N)+E_2(N)$, and the primes together with all empty-window squares attain equality.

Deleting $S$ from a longest unrestricted chain shows $S(N)\ge f(N)-f_A(N)$. Conversely $S(N)\le E(N)+O_{r,M}(N^s)$ by construction. Use $E(N)\le f(N)-\pi(N)$ and $E_2(N)\le\sqrt N$ for the claimed error. The bound $E(N)=o(\pi(N))$ implies density one.
