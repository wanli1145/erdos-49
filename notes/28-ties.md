# 28. The contribution of equal totients in the dyadic family

These are AI-assisted mathematical arguments, without a Lean certificate. Let $f(N)$ and $M(N)$ be the unrestricted maximum chain lengths for strictly increasing and nondecreasing totients respectively. The exact question here concerns $f$. On the family $\mathcal D=\{2^b q:b\ge1,\ q\text{ odd prime}\}$ write $L(x),W(x)$ for the corresponding maxima through $x$ and $D(x)$ for the count of all its terms. All three vanish at zero. Put

$$
G(x)=x^{29/40}/(\log(ex))^{\log 2/(2\log 3)},\qquad u(x)=x/\log^2 x
$$

for $x\ge2$. The relevant prime-pair sum is

$$
S(x)=\sum_{b\ge2}\ \sum_{\substack{q\le x/2^b\\q\ {\rm odd\ prime}}}
\ \sum_{1\le d<b}\mathbf 1_{\mathbb P}(2^d(q-1)+1).
$$

**Results.** For some fixed $K>2$, as $x$ tends to infinity,

$$
\begin{aligned}
0&\le S(x)-(W(x)-L(x))\ll x(\log\log x)^2/\log^3 x,\\
x/\log^K x&\ll W(x)-L(x)\le S(x)\ll u(x),\\
x/\log^K x&\ll D(x)-W(x).
\end{aligned} \tag{28.1}
$$

There is a corresponding unrestricted reduction

$$
0\le M(N)-\pi(N)-\max_{0\le b\le N}\{W(b)-\pi(b)\}\ll G(N). \tag{28.2}
$$

The maximum is over integers. For positive constants $c,c'$ we obtain for all sufficiently large $N$

$$
\begin{aligned}
M(N)&\le D(N)-cN/\log^K N,\\
f(N)-\pi(N)&\le (1-c'/\log^{K-2}N)(M(N)-\pi(N))+O(G(N)).
\end{aligned} \tag{28.3}
$$

The difference $M(N)-f(N)$ is at most $S(N)+O(G(N))$. We do **not** infer an unrestricted lower bound of order $N/\log^K N$ on this difference. The two maxima can be taken at very different cutoffs.

## 1. An exact rule for the gain

As in [Note 3](03-envelope.md), the intervals $J_n=(2\varphi(n),n]$ for $n\in\mathcal D$ are aligned dyadic intervals, disjoint or nested, with distinct right endpoints. Order the intervals ending by $x$ by containment, making a forest. A vertex $v$ has $m(v)$ proper descendants, of which $t(v)$ have the same left endpoint as $v$. Every proper descendant ends earlier, so these counts and its whole subtree are unchanged by enlarging $x$. We have $S(x)=\sum_v t(v)$ since the cofactor at layer difference $d$ for such a descendant must be $2^d(q-1)+1$.

For example, $J_{40}=(32,40]$ contains $J_{34}=(32,34]$ with the same left endpoint. The possible intermediate cofactor $9$ is composite. Thus the layer difference is two even though this is a parent-child pair in the forest. The parent and child can both be selected in a weak chain, whereas $\varphi(34)=\varphi(40)=16$ excludes choosing both in a strict one.

Let $w(v)$ be the maximum nondecreasing chain size in this subtree, and let $A(v)$ be the sum of $w(c)$ over its direct children. Then

$$
w(v)=\max\{A(v),1+t(v)\},\qquad A(v)\ge t(v).
$$

Omitting $v$ permits concatenation from every child. Including $v$ permits precisely the descendants sharing its left endpoint, all mutually compatible. The inequality follows by taking those same descendants alone. Thus $w(v)-A(v)=\mathbf1_{A(v)=t(v)}$. Sum over the forest. The children's contributions cancel, leaving the sum over the roots. Since the strict optimum counts leaves, we get

$$
W(x)-L(x)=\sum_{v:\ m(v)>0}\mathbf1_{A(v)=t(v)}. \tag{28.4}
$$

In particular this difference is nondecreasing in $x$. A nonleaf with $t=0$ adds nothing and a vertex with $m=t=1$ contributes one. More generally every nonleaf with $m=t$ contributes one. This proves

$$
0\le S(x)-(W(x)-L(x))\le\sum_v t(v)(m(v)-1).
$$

We will truncate **before** estimating this last sum, bounding each omitted vertex's loss simply by $t(v)$.

## 2. Estimating the loss from multiple descendants

Write $F(r)=r/\varphi(r)$ for positive integers. In addition to the fixed-moment bound $\sum_{r\le R} F(r)^k\ll_k R$ of [Note 15, §2](15-pairs.md), we need

$$
\sum_{d\le B} F(2^d-1)^3\ll B. \tag{28.5}
$$

For odd squarefree $s$ put $g(s)=\prod_{\ell\mid s,\ \ell\ {\rm prime}}((1-1/\ell)^{-3}-1)$. Expand the cube as a sum of $g(s)$ over squarefree divisors. For $s>1$ the number of $d\le B$ contributing to it is at most $B/\operatorname{ord}_s(2)$. For $2^i\le\operatorname{ord}_s(2)<2^{i+1}$ all such $s$ divide $Q_i=\prod_{1\le j\le2^{i+1}}(2^j-1)$. The sum of $g(s)/\operatorname{ord}_s(2)$ in this group is at most $2^{-i}F(Q_i)^3\ll2^{-i}(1+i)^3$. Here $\log Q_i\ll4^i$ and $F(r)\ll1+\log\log(3r)$ by Mertens' product bound, splitting the prime factors at $\log(3r)$ and estimating the larger ones by their number. Summation and the $s=1$ term give (28.5).

Put $B=\lfloor 2\log_2\log x\rfloor$ where the subscript denotes the base. Beyond $B$ the sum of $t(v)$ is

$$
\le\sum_{b>B} b\,\pi(x/2^b)\ll Bx/\log^3 x+\sqrt x\log x
$$

by splitting at $b=(\log_2 x)/2$. For $b\le B$ put $Y=x/2^b$. The two-form bound of [Ford, Theorem 2.5](https://ford126.web.illinois.edu/sieve2023.pdf#page=19) as applied in Note 15 gives $O(YF(2^d-1)^2/\log^2 x)$ for each $d<b$. By (28.5) and $\sum b2^{-b}<\infty$ this proves $S(x)\ll u(x)$.

Now count $t(v)(m(v)-1)$ in layer $b\le B$. Fix the first descendant at layer difference $d$ with offset $a=2^d-1$. The other descendant has layer difference $e<b$, $e\ge1$, and arbitrary odd offset $1\le a'<2^e$ with $(e,a')\ne(d,a)$. Three forms must be prime,

$$
n,\quad 2^d n-a,\quad 2^e n-a'.
$$

With $v_0=|2^{\max(e-d,0)}a-2^{\max(d-e,0)}a'|$ we have $0<v_0<2^{\max(d,e)}$ by parity and distinctness. The same three-form bound as in Note 15, including the inadmissible case, gives

$$
\ll (Y/\log^3 x) F(a)^3F(a')^3F(v_0)^3
$$

possibilities. Each $v_0$ occurs for at most two $a'$ with $d,e$ fixed. Cauchy–Schwarz and the sixth moment give

$$
\sum_{a'}F(a')^3F(v_0)^3\ll 2^{(e+\max(d,e))/2}.
$$

Summing over $e<b$ costs $O(2^b)$ for every $d$. Summing $F(a)^3$ over $d<b$ costs $O(b)$ by (28.5). Hence each layer costs $O(bx/\log^3 x)$, proving the first line of (28.1).

## 3. Lower bounds for both differences

We use [Maynard, Theorem 3.4](https://arxiv.org/pdf/1405.2593#page=3) with $m=2$, $\varepsilon=1/4$ and length $X$. For some fixed $K$ the number of arguments in $[X,2X]$ giving two or more primes among any of the fixed admissible families of $K$ linear forms below is $\gg X/\log^K X$. The leading coefficients are positive constants and the constant terms nonnegative, so Maynard's size conditions hold for large $X$. A larger exponent in the final estimates is harmless.

**Gain from ties.** Start with $2^i n+1$ for $1\le i\le K$. For each $1\le k\le K$ and odd $3\le c<2^k$ force $2^k n+c$ to be composite. Choose a distinct odd prime $P_{k,c}$ for each condition that divides none of the integers $2^k-c2^i$ for $1\le i\le K$. None of these integers is zero since $c>1$ is odd. Set $n\equiv-c2^{-k}\pmod{P_{k,c}}$. By the Chinese remainder theorem write $n=Pt+r$, where $P$ is the product of these primes and $0\le r<P$. For large $t$ each forced value exceeds its divisor.

The forms $2^i(Pt+r)+1$ are admissible. At primes dividing $P$ all the forms avoid zero by construction. At other primes use $Pt+r\equiv0$. For simultaneous primes at $i<j$, the vertex with cofactor $q=2^i n+1$ in layer $b=1+j-i$ has a descendant with cofactor $2^j n+1$. Every descendant must have cofactor $2^{i+d}n+c$ with $1\le d\le j-i$ and odd $1\le c<2^d$. Only $c=1$ can occur. Hence $m(v)=t(v)>0$ at this vertex, so (28.4) counts it.

**Loss even allowing ties.** Use instead

$$
q_i=64^i n+(2\cdot64^i+1)/3,\qquad 1\le i\le K .
$$

These forms are odd, take value $1\bmod3$ at $n=0$ since $64\equiv1\bmod9$, and avoid zero modulo each prime $\ell>3$ at $n\equiv-2/3$. For prime values $q_i,q_j$ with $i<j$, set $d=6(j-i)$. Then

$$
q_j=2^d q_i-(2^d-1)/3.
$$

The interval in layer $1+d$ with cofactor $q_i$ contains the layer-one interval with cofactor $q_j$ with a strictly larger left endpoint. Every nondecreasing chain omits at least one of these two vertices.

In each construction take $X=\lfloor c_0 x\rfloor$ for a fixed sufficiently small $c_0>0$ so every endpoint used is at most $x$. This is possible since the finitely many endpoints are fixed positive affine functions of the argument. Choose one successful pair per argument. In the first construction each vertex counted has multiplicity at most $\binom K2$, since given the indices its endpoint determines the argument. In the second each omitted vertex can account for at most $2\binom K2$ choices by the same reasoning at either endpoint. This proves the lower bounds in (28.1).

## 4. Passing to all integers

Here are the changes needed in [Note 13](13-reduction.md) and [Note 26, §4](26-logarithm.md) to prove (28.2). The lower bound follows by appending all primes above each cutoff to an optimal weak dyadic chain.

For the upper bound discard $1$, powers of two above $2$ and dyadic terms $d=2^j q$ with $2^j>d^{2/5}$, in total $O(N^{3/5})$ terms as in Note 13. Suppose a last remaining dyadic term $b$ exists. Let $p_0$ be the last selected prime before $b$, if any, and set $y_0=2(p_0-1)$, or $0$ in its absence. Since $2\varphi(b)\ge y_0$, we have $b>y_0$. No prime or dyadic term is selected in $(p_0,y_0]$. By [Note 12](12-horizontal.md) and [Tao's asymptotic](https://doi.org/10.1007/s44007-024-00115-z) the prefix through $y_0$ has size at most $(1.5+o(1))p_0/\log p_0$ for large $p_0$. This is at most $W(y_0)$ since $W\ge L$ and $L(t)\sim\pi(t)$ by [Note 15](15-pairs.md). Bounded values cost $O(1)$.

Group the remaining selected dyadic terms after $y_0$ by equality of their left endpoints. They occur in consecutive groups in the dyadic subsequence. For each group let $x$ be its last term, $r$ its size, and $y$ the last term of the previous group, starting with $y_0$. The common left endpoint of this group is at least $y$. Indeed overlapping intervals from distinct groups would have to be nested with different left endpoints, forbidden by nondecreasing order. For the first group use $2\varphi(n)\ge y_0$. Consequently

$$
W(x)-W(y)\ge r,\qquad W(x)-W(y)\ge L(x)-L(y).
$$

The first inequality follows by concatenation and the second by (28.4). Also $r=O(\log x)$ since there is at most one term per layer with this left endpoint.

Put $h=x-y$ and let $k$ count the other selected terms in $(y,x]$. All are composites outside $\mathcal D$. Each satisfies

$$
y-x^{2/5}\le2\varphi(n)<x,\qquad |2\varphi(n)-n|\le h+x^{2/5}.
$$

For the lower bound use $2\varphi(y)\ge y-y^{2/5}$ for a genuine endpoint and $2\varphi(n)\ge y_0$ for the initial one. The upper bound uses $2\varphi(x)<x$ even with ties. Bound the positive parts of $k+r-W(x)+W(y)$ as follows.

* If $h\le10x^{0.45}$ they are at most $k$. The even terms are excluded exactly as in Note 13, §2. The odd terms over $X\le x<2X$ together cost $O(G(X))$ by Note 26, §4.
* If $10x^{0.45}<h<x^{0.99}$ then $k=o(h/\log x)$ by Note 13, §3. Its odd estimate ignores order and its even estimate uses the nondecreasing grid bound of [Note 1](01-concentration.md). A positive part requires $\pi(x/2)-\pi(y/2)\le k+r+1=o(h/\log x)$ by the layer-one leaves. The same disjoint packing and [Järviniemi, Theorem 3.2](https://arxiv.org/pdf/2212.10965#page=11) give total length $O(X^{0.64})$ for these gaps per dyadic range.
* For $h\ge x^{0.99}$ the tiling in Note 13, §4 gives $L(x)-L(y)-k\gg h/\log x$ for large $x$. Its margin absorbs $r$.

Thus the prefix through $b$ costs at most $W(b)+O(G(N))$ by telescoping and geometric summation.

For the suffix put $b=0$ if no dyadic term remains. Up to one less than the next selected prime, or through $N$ if none, use the same horizontal estimate as Note 26, §4. If the next prime is $t+1$, consider each nonempty block of composites between selected primes or after the final prime in this suffix. Set $a$ equal to its first totient, $x$ to its last term, $h=x-a$, and $k$ to its size. Since $a\ge t$, the interval $(a,x]$ lies entirely in the suffix $(t,N]$, including when $a=t$. The preceding prime can now be $a+1$, hence the block costs at most $k+1-(\pi(x)-\pi(a))$ in excess of the primes. Indeed all primes in $(a,x]$ other than that possible first one are omitted. Such intervals are disjoint since the next first totient is at least the intervening prime minus one, hence at least $x$. Their closed versions may touch, so use alternate blocks for closed-interval packing.

For $h>x/2$ the third row of [Note 3, §2](03-envelope.md) applies by the nondecreasing version of [Note 2](02-local.md), giving a margin of order $x/\log x$ for large $x$. For $x^{0.525}\le h\le x/2$ the margin in [Note 5, §§2–3](05-short-blocks.md) is $\gg h/\log x$ and also absorbs one. The estimates there for composites use nondecreasing grids. For $h<x^{0.525}$ a positive cost still forces $\pi(x)-\pi(a)\le k=o(h/\log x)$ by Note 5, §4. The packing there, applied to alternate blocks, gives $\sum h\ll_\nu X^{0.57+\nu}$ per dyadic range for these blocks. Take $\nu=0.01$. Even charging their full lengths plus one is sufficient since $X^{0.58}=o(G(X))$. This completes (28.2).

## 5. Consequences for strict chains

The proof in [Note 15, §5](15-pairs.md) transfers the bound $D-W\gg x/\log^K x$ through (28.2) just as it transferred the bound for $D-L$. On $[N/2,N]$ the difference $D(t)-\pi(t)$ is increasing up to $O_K(N/\log^{K+1}N)$ by the smooth approximation there. On the lower half its maximum is at most $(\log 2+o(1))u(N)$ while $D(N)-\pi(N)\sim2\log 2\cdot u(N)$. This proves the first part of (28.3).

For the second part, choose $b$ maximizing $L(b)-\pi(b)=E(N)$ through $N$. For $b$ sufficiently large,

$$
M(N)-\pi(N)\ge W(b)-\pi(b)
\ge E(N)+c_1 b/\log^K b
\ge (1+c_2/\log^{K-2}N)E(N),
$$

using $E(N)\le D(b)-\pi(b)\ll u(b)$. For bounded $b$ the claim with an additive $O(1)$ is immediate. Now use $f(N)-\pi(N)=E(N)+O(G(N))$ from Note 26 and invert the factor. In the other direction (28.2) and monotonicity in (28.4) give $M(N)-f(N)\le W(N)-L(N)+O(G(N))$.

Finally, if $H=D-L$, the exact second-order relation for the weak maximum is

$$
\limsup_{N\to\infty}\frac{M(N)-\pi(N)}{u(N)}
=\max\left(0,2\log 2-\liminf_{x\to\infty}\frac{H(x)-S(x)}{u(x)}\right).
$$

Indeed $D-W=H-S+o(u)$ by (28.1), so the running-maximum argument of Note 15, §3 applies. The corresponding strict formula uses $H$ itself. Neither the unknown prime-pair counts nor the error term here allow us to conclude $f(N)=\pi(N)$ for all $N$.
