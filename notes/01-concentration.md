# 1. A lattice bound and concentration on one large prime

**Claim.** Let $S\subset[1,X]\cap\mathbb N$ have nondecreasing totients, and let $2\le Y\le X$. The number of its elements divisible by at least two primes greater than $Y$, counted with multiplicity, is

$$
\ll X(\log(2X))^2 Y^{-1/40}.
$$

Unsubscripted logarithms are natural. $\log_2$ in these notes denotes the logarithm to base two. This estimate is uniform in $S$. The purpose is to treat even two nearly equal large factors without discarding every such integer. Compare the decomposition in [Tao, §§2–3](https://arxiv.org/abs/2309.02325).

## A lattice lemma

Let $P\ge Q\ge 2$. Consider distinct integer pairs $(p,q)$ in $[P,2P)\times[Q,2Q)$, with no primality requirement. Suppose their two coordinates

$$
u=pq,\qquad v=(p-1)(q-1)
$$

are simultaneously nondecreasing in some ordering of the pairs. Then their number is $O(PQ^{1-1/40})$.

**Proof.** Bounded $Q$ follows by increasing the absolute constant. Put $K=\lfloor Q^{1/20}\rfloor$, $r=P/Q$ and $w=P/K$. Partition the $(u,v)$ plane into half-open squares of side $w$. Both indices are nondecreasing and range over $O(QK)$ integers. Thus only $O(QK)$ squares are visited.

Fix one visited square with $t\le u<t+w$. We have $t\asymp PQ$. Since $p+q=u-v+1$, the sum lies in an interval of length $2w$. Replacing $p$ by $t/q$ extends this by at most $w/Q$. Therefore $g(q)=q+t/q$ lies in some interval of length at most $3w$. On $[Q,2Q]$,

$$
g''(q)=2t/q^3\asymp P/Q^2.
$$

On either side of its minimum, a segment of length $s$ has variation at least $cPs^2/Q^2$, by integrating the derivative starting at the endpoint nearest the minimum. Consequently the possible $q$ lie in at most two intervals, each of length $O(Q/\sqrt K)$.

If $r\ge K$, there are at most $1+w/q\ll r/K$ possible $p$ per $q$. This gives $O(P/K^{3/2})$ pairs in the square. Suppose now $1\le r<K$. There is at most one $p$ per $q$, and it requires

$$
\|F(q)\|\le r/K,\qquad F(s)=t/s,
$$

where the norm denotes distance to the nearest integer. Here is an elementary count, including nearly integral slopes.

1. Call an integer $q$ bad if $\|hF'(q)\|\le K^{-5}$ for some integer $1\le h\le K^2$. On $[Q,2Q]$, $F''\asymp r/Q$. For fixed $h$, the increasing function $hF'$ ranges over length $O(hr)$ and has derivative $\gg hr/Q$. Each relevant integer gives an interval of length $O(Q/(hrK^5))$. Thus there are $O(hr+Q/K^5)$ bad points for this $h$, and $O(K^5+Q/K^3)$ altogether.
2. At a good integer $q$, Dirichlet approximation gives coprime integers $a,h$ with $1\le h\le K^5$ and $|hF'(q)-a|\le K^{-5}$. Indeed, pigeonhole the $K^5+1$ multiples modulo one and reduce the fraction. Goodness implies $h>K^2$. For $0\le j<h$ staying in the interval, Taylor's theorem gives

$$
F(q+j)=F(q)+ja/h+O(K^{-5}+K^{11}/Q).
$$

A full run of $h$ such integers samples a translated grid of mesh $1/h$ up to this error. Since $Q\ge K^{20}$, at most $O(1+hr/K)=O(hr/K)$ of them meet the distance test.
3. Scan each of the two intervals from the left. Count a bad starting integer individually. At a good start take the whole run of $h$ integers and advance past it. If the run would exceed the interval, count the remaining at most $K^5$ integers trivially. This charges every candidate once within the interval. The bound per square is

$$
\ll (Q/\sqrt K+1)r/K+Q/K^3+K^5\ll P/K^{3/2}.
$$

Multiplying by the number of squares gives $O(PQ/\sqrt K)$, proving the lemma.

## Passage to totients

Integers divisible by $s^2$ for some prime $s>Y$ number $O(X/Y)$ by summing $X/s^2$. In the rest of the set, write $n=dpq$ with $p>q>Y$ its largest two prime factors. For fixed $d$ we have $\gcd(d,pq)=1$ and

$$
n/d=pq,\qquad \varphi(n)/\varphi(d)=(p-1)(q-1).
$$

Partition $p,q$ into dyadic ranges with left endpoints $P\ge Q>Y/2$. For fixed $P,Q$, there are at most $X/(PQ)$ choices of $d$. The lemma bounds the count across these choices by $O(XQ^{-1/40})$. Summing over $O(\log^2(2X))$ ranges proves the claim.

## A useful corollary

Let $T=\log X$, $Y=\exp(T^{1/4})$ and $Z=\exp(\eta\sqrt T)$ for any fixed $\eta>0$. Apart from $O_\eta(X\exp(-c_\eta T^{1/4}))$ elements, for a constant $c_\eta>0$, the chain consists of

$$
n=mp,\qquad p>Y\ \text{prime},\quad m\le Z,\quad p\nmid m,\quad n\ge X/Z.
$$

Indeed, remove the elements from the claim and the integers below $X/Z$. For each remaining $n$, let $m$ be the part supported on primes at most $Y$. To remove $m>Z$, take $\alpha=1/\log Y$. The union bound and Rankin's trick give

$$
X\sum_{\substack{m>Z\\s\mid m,\ s\ \mathrm{prime}\Rightarrow s\le Y}}1/m
\le X Z^{-\alpha}\prod_{s\le Y,\ s\ \mathrm{prime}}(1-s^{-1+\alpha})^{-1}.
$$

The product is $(\log Y)^{O(1)}$ by Mertens' bound on the sum of reciprocal primes, since $s^\alpha\le e$ and $\alpha<1/4$ for large $X$. The saving is $Z^{-\alpha}=\exp(-\eta T^{1/4})$. A remaining integer cannot equal its smooth part because $X/Z>Z$. This proves the corollary.

The discarded count is an upper bound for a chain. It need not vanish and cannot on its own establish exact maximality.
