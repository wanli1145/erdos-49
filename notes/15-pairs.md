# 15. An averaged prime-pair criterion for the second-order coefficient

Let $f(N)$ be the maximum size of a strictly totient-increasing chain in $[1,N]$. Recall from [Note 3](03-envelope.md) that $D(x)$ counts the integers $2^b q\le x$ with $b\ge1$ and $q$ an odd prime, and $L(x)$ is the maximum chain size in this family. Write

$$
u(x)=\frac{x}{\log^2 x},\qquad \lambda=\log 2,\qquad H(x)=D(x)-L(x).
$$

All logarithms are natural unless a base is indicated. We use real cutoffs for counting functions and integral cutoffs for $f$.

**Unconditional results.** The coefficient $2\lambda$ in the bound of Note 3 admits a strict improvement if and only if the sum of prime-pair counts in (15.1) below has a positive lower limit after normalization by $u(x)$, for some fixed $C>0$. We also prove that there are absolute constants $c>0$ and $K>2$ such that for all sufficiently large $N$,

$$
f(N)\le D(N)-c\,\frac{N}{\log^K N}.
$$

This last saving is $o(u(N))$. The positivity condition for a strict improvement of the coefficient remains open here. Section 4 gives a separate sufficient hypothesis for ruling out long blocks of nonnegative weight.

## 1. Prime pairs and the count of nonleaves

For an odd prime $q$ and $b\ge1$, put

$$
m_b(q)=\sum_{1\le d<b}\ \sum_{\substack{1\le a<2^d\\a\ \mathrm{odd}}}
\mathbf 1_{\mathbb P}(2^d q-a),
$$

where $\mathbb P$ denotes the primes. The interval $(2^b(q-1),2^b q]$ contains a shorter interval of the family exactly when $m_b(q)>0$. Indeed a descendant in layer $b-d$ has odd prime cofactor in $(2^d(q-1),2^dq)$, and each such cofactor gives a descendant. The leaf formula of Note 3 gives

$$
H(x)=\sum_{b\ge1}\ \sum_{\substack{q\le x/2^b\\q\ \mathrm{odd\ prime}}}
\mathbf 1_{\{m_b(q)>0\}}.
$$

For $C\log x\ge1$ put $B=1+\lfloor\log_2(C\log x)\rfloor$. Define

$$
T_C(x)=\sum_{b=2}^B\ \sum_{\substack{q\le x/2^b\\q\ \mathrm{odd\ prime}}}m_b(q).
\tag{15.1}
$$

This sum counts prime pairs with multiplicity. To see the averaging explicitly, put

$$
P_d(y)=\sum_{\substack{q\le y/2^d\\q\ \mathrm{odd\ prime}}}
\ \sum_{\substack{1\le a<2^d\\a\ \mathrm{odd}}}\mathbf 1_{\mathbb P}(2^d q-a).
$$

Then $T_C(x)=\sum_{j,d\ge1,\ j+d\le B}P_d(x/2^j)$ by putting $j=b-d$. Equivalently $P_d(y)$ counts odd primes $r$ for which $q=\lceil r/2^d\rceil$ is an odd prime and $2^d q\le y$. This is the type of pair considered in [Tao, §4.2](https://arxiv.org/pdf/2309.02325#page=17).

## 2. Uniform control of repeated witnesses and omitted layers

There is an absolute constant $A>0$ such that for all sufficiently large $x$, uniformly for $1/\log x\le C\le\log x$,

$$
\begin{aligned}
T_C(x)-ACu(x)&\le H(x)
\le T_C(x)+\left(1+O\left(\frac{\log\log x}{\log x}\right)\right)\frac{u(x)}{C},\\
T_C(x)^2&\le H(x)\big(T_C(x)+ACu(x)\big).
\end{aligned}
\tag{15.2}
$$

The implicit constant is absolute. The principal estimate is

$$
\sum_{b=2}^B\ \sum_{\substack{q\le x/2^b\\q\ \mathrm{odd\ prime}}}
m_b(q)(m_b(q)-1)\le ACu(x).
\tag{15.3}
$$

Fix a layer $b$ and set $Y=x/2^b$. In the given range $2^B\le2(\log x)^2$, so $\log Y\asymp\log x$ uniformly. Each ordered pair of distinct witnesses uses three forms

$$
n,\qquad 2^d n-a,\qquad 2^e n-a',
$$

where we can suppose $1\le d\le e<b$ at a cost of at most a factor of two. Both offsets are odd and lie between $1$ and the corresponding power of two minus one. Put $v=|a'-2^{e-d}a|$. If $e>d$, parity shows that $v\ne0$. If $e=d$, distinctness gives the same conclusion. In both cases $v<2^e$.

Write $F(t)=t/\varphi(t)$ on positive integers. By [Ford, Theorem 2.5](https://ford126.web.illinois.edu/sieve2023.pdf#page=19), the number of $n\le Y$ with all three forms prime is

$$
\ll \frac{Y}{\log^3 Y}F(a)^3 F(a')^3 F(v)^3.
$$

Indeed the forms are primitive and the product of their leading coefficients and pairwise determinants has absolute value $2^{2d+e}aa'v$. The factor at $2$ is bounded. If the forms are inadmissible, some prime divides their product at every argument. One of the three values must then equal that prime, leaving at most three arguments, which the same bound covers.

For each fixed positive integer $k$,

$$
\sum_{t\le R}F(t)^k
\le R\prod_{p\ \mathrm{prime}}\left(1+\frac{(1-1/p)^{-k}-1}{p}\right)
\ll_k R.
$$

Expand the product defining $F(t)^k$ over squarefree divisors and count multiples. The displayed product converges since its factors are $1+O_k(p^{-2})$. Over the allowed offsets $(a,a')$, the sums of $F(a)^9$ and $F(a')^9$ are each $O(2^{d+e})$. For a given $v$ there are at most $2\cdot2^d$ pairs, by first choosing $a$ and then the sign in $a'=2^{e-d}a\pm v$. Hence the sum of $F(v)^9$ has the same bound. Hölder's inequality gives

$$
\sum_{a,a'}F(a)^3 F(a')^3 F(v)^3\ll 2^{d+e},
$$

where equal witnesses are always excluded. Summing first over $d,e$ and then over $b$ bounds the left side of (15.3) by

$$
\ll\sum_{b=2}^B \frac{x}{2^b\log^3 x}\,2^{2b}
\ll\frac{2^B x}{\log^3 x}\ll C u(x).
$$

The lower bound for $H$ in (15.2) follows from $m-\mathbf 1_{\{m>0\}}\le m(m-1)$ for integers $m\ge0$. Cauchy–Schwarz on the nonzero terms of (15.1) gives the second line of (15.2) using $m^2=m+m(m-1)$.

For the upper bound, each counted nonleaf in the first $B$ layers contributes at least once to $T_C$. All later layers together cost at most

$$
\sum_{b>B}\pi(x/2^b)
\le\frac{x}{2^B\log x}\left(1+O\left(\frac{B+1}{\log x}\right)\right)+O(\sqrt x).
$$

For $b\le(\log_2 x)/2$ use the prime number theorem in the form $\pi(x/2^b)=x(1+O((b+1)/\log x))/(2^b\log x)$ and sum the geometric series and its first moment. For larger $b$ count all positive integer cofactors. Since $C\log x<2^B\le2C\log x$ and $B=O(\log\log x)$, this proves (15.2).

For comparison, $H(x)\ll u(x)\log\log x$ unconditionally. Take $C=1$ in (15.2). Ford's theorem for $n,2^d n-a$ bounds the count for each offset in layer $b$ by $O(YF(a)^2/\log^2 Y)$. These forms are admissible since at $2$ only one residue is excluded and at odd primes at most two are excluded. The moment bound with $k=2$ and $\sum_{d<b}2^d\le2^b$ give $O(u(x))$ per layer, hence the claim.

## 3. An equivalence and a necessary condition

Set

$$
\rho=\limsup_{N\to\infty}\frac{f(N)-\pi(N)}{u(N)},\qquad
\eta=\liminf_{x\to\infty}\frac{H(x)}{u(x)}.
$$

Then

$$
\rho=\max(0,2\lambda-\eta).
\tag{15.4}
$$

Here the right side is zero if $\eta=+\infty$. In fact Note 3 gives $D(x)-\pi(x)=(2\lambda+o(1))u(x)$ and

$$
f(N)-\pi(N)=\max_{0\le t\le N}(L(t)-\pi(t))+o(u(N)).
$$

The maximum includes zero and the term at $N$, which gives the lower bound in (15.4). Here $H(x)=H(\lfloor x\rfloor)$ and $u(\lfloor x\rfloor)\sim u(x)$, so $\eta$ is unchanged by taking integer cutoffs. For any $\delta>0$, all sufficiently large $t$ have $L(t)-\pi(t)\le(\max(0,2\lambda-\eta)+\delta)u(t)$. The function $u$ is eventually increasing, and the bounded initial segment contributes $O(1)$ to the maximum. This proves the upper bound.

**Criterion.** The following are equivalent.

1. $\rho<2\lambda$.
2. For some fixed $C>0$, $\liminf_{x\to\infty}T_C(x)/u(x)>0$.

Indeed (15.4) identifies the first condition with $\eta>0$. If $\eta>0$, choose $C$ with $1/C<\eta$ and apply the upper bound on $H$ in (15.2). Conversely, if $T_C(x)/u(x)\ge\delta>0$ eventually, the second line of (15.2) gives $H(x)/u(x)\ge\delta^2/(\delta+AC)$, since $t^2/(t+AC)$ increases for $t>0$.

**Necessary condition for the original question.** Even the estimate $f(N)-\pi(N)=o(u(N))$ requires $\eta\ge2\lambda$. Hence it requires

$$
\liminf_{x\to\infty}\frac{T_C(x)}{u(x)}\ge 2\lambda-\frac1C
\qquad\text{for every fixed } C>0.
$$

Under this same necessary condition, taking $C=\log\log x$ in the uniform bound also shows that for every sufficiently large $x$ there must be indices $j,d\ge1$ with $j+d\le B$ and

$$
\frac{P_d(x/2^j)}{u(x/2^j)}
\ge \frac{2\lambda^2-o(1)}{\log\log x}.
$$

Indeed $T_C(x)\ge(2\lambda-o(1))u(x)$, while $\sum_{j=1}^{B-1}(B-j)u(x/2^j)\le (1+o(1))B u(x)$ and $B\sim(\log\log x)/\lambda$.

## 4. A sufficient hypothesis for long blocks

Assume

$$
\liminf_{y\to\infty}
\frac{1}{u(y)}
\sum_{\substack{d\ge1\\2^d\le\log y/\log\log y}}P_d(y)>2\lambda .
\tag{15.5}
$$

This is an unproved lower bound on a sum. It requires no individual asymptotic for any fixed pair of forms. Choose $a>2\lambda$ strictly below the lower limit, and fix $J$ with $a(1-2^{-J})>2\lambda$. In (15.2) take $C=(\log\log x)^{-1/2}$. For each $1\le j\le J$ put $y=x/2^j$. Every $d$ in (15.5) then satisfies $2^{d+j-1}\le C\log x$ for all sufficiently large $x$. Thus $j+d\le B$, and

$$
H(x)\ge T_C(x)-ACu(x)
\ge a\sum_{j=1}^J u(x/2^j)-o(u(x))
=\big(a(1-2^{-J})+o(1)\big)u(x).
$$

Consequently $L(x)\le\pi(x)-c_0u(x)$ eventually for some $c_0>0$. This is hypothesis (L) of [Note 6, §2](06-long-blocks.md). It rules out nonnegative weights for all sufficiently large long blocks. The short blocks and finite cases still require separate arguments for exact equality.

The three fixed Hardy–Littlewood hypotheses of Note 6 imply (15.5) already from $d=1,2$. In the notation of that note their contribution divided by $u(y)$ tends to $2C_2/2+(2C_2+4C_2)/4=5C_2/2>2\lambda$, using $C_2\ge2/\pi$.

## 5. An unconditional saving below the full count $D(N)$

Following [Tao, §4.2](https://arxiv.org/pdf/2309.02325#page=17), use the forms $2^i n+1$. We need a lower bound for the union over pairs of indices on every sufficiently large scale. [Maynard, Theorem 3.4](https://arxiv.org/pdf/1405.2593#page=3) with $m=2$, $\varepsilon=1/4$ and interval length $X$ gives a fixed integer $K$ such that

$$
\#\{X\le n\le2X:\ \text{at least two of }2^i n+1,\ 1\le i\le K,\ \text{are prime}\}
\gg X/\log^K X.
$$

We can enlarge $K$ to be at least three. The forms are distinct, admissible by taking $n=0$ modulo each prime, and have fixed positive coefficients, so the coefficient bounds hold for large $X$.

Take $X=\lfloor x/2^{K+3}\rfloor$. For each such $n$ choose a pair $i<j$ giving primes $q=2^i n+1$ and $r=2^j n+1$. Then

$$
r=2^{j-i}(q-1)+1,\qquad
2^{1+j-i}q=2^{j+1}n+2^{1+j-i}\le x
$$

for large $x$. This gives a nonleaf in layer $1+j-i$. For each fixed pair $i,j$ the endpoint determines $n$, so the multiplicity is at most $\binom K2$. Hence

$$
H(x)\gg x/\log^K x
\qquad (x\text{ sufficiently large}).
\tag{15.6}
$$

To transfer (15.6) through the running maximum in Note 3, put $R=\lfloor(\log_2 N)/3\rfloor$. Uniformly for $N/2\le t\le N$,

$$
D(t)-\pi(t)=G_N(t)+O_K(N/\log^{K+1}N),\qquad
G_N(t)=\sum_{b=1}^R\operatorname{li}(t/2^b)-\operatorname{li}(t).
$$

Indeed the omitted layers cost $O(N2^{-R})$, removing the prime $2$ costs $O(R)$, and all arguments are at least $N^{2/3}/2$. Use the prime number theorem with an arbitrary fixed logarithmic saving, for example [Johnston and Yang, Corollary 1.3](https://arxiv.org/pdf/2204.01980), and sum the geometric weights. On this interval

$$
G_N'(t)=\sum_{b=1}^R\frac{2^{-b}}{\log t-b\lambda}-\frac1{\log t}
\ge-\frac{2^{-R}}{\log t}+\frac{\lambda}{2\log^2 t}>0
$$

for large $N$, keeping just the first positive correction from $b=1$. Thus (15.6) gives $L(t)-\pi(t)\le D(N)-\pi(N)-c_1N/\log^K N$ uniformly on the upper half for some $c_1>0$.

For $t\le N/2$, Note 3 and eventual monotonicity of $u$ bound $L(t)-\pi(t)$ by $(2\lambda+o(1))u(N/2)=(\lambda+o(1))u(N)$. This leaves a larger margin. The error $O(N^{1-10^{-5}})$ in Note 3 is $o(N/\log^K N)$, so the claimed unconditional bound on $f(N)$ follows.
