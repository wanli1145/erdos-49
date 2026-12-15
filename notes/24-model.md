# 24. A comparison model for the dyadic obstruction

This AI-assisted working argument concerns an **artificial set of odd integers**. Its elements need not be prime. We test which information about a set of integers can determine the nonleaf count used in [Note 15](15-pairs.md). There is no change to the actual totient function and no new upper or lower bound for the prime-pair counts of the real primes.

## 1. What the model shows

For a set $\mathcal A$ of odd integers greater than one write $A(x)$ for its counting function. Associate to $2^bq$, $b\ge1$, $q\in\mathcal A$, the interval

$$
(2^b(q-1),2^bq].
$$

Write $D_{\mathcal A}(x)$ for the number of these intervals ending through $x$, $H_{\mathcal A}(x)$ for the number among those ending through $x$ containing a strictly smaller member of the family, and $L_{\mathcal A}=D_{\mathcal A}-H_{\mathcal A}$. The intervals are aligned and dyadic. Their right endpoints are distinct, so $L_{\mathcal A}(x)$ is the maximum number of disjoint intervals ending through $x$. This is the combinatorial part of [Note 3](03-envelope.md).

Put $u(x)=x/\log^2 x$ and $\lambda=\log 2$. All logarithms without a base are natural.

**Theorem.** For each fixed $\theta\ge0$ there exists such a set $\mathcal A$ satisfying the distribution estimates below, with

$$
H_{\mathcal A}(x)\sim
\begin{cases}
\theta u(x),&\theta>0,\\
u(x)/\log\log x,&\theta=0.
\end{cases}
\tag{M1}
$$

In particular

$$
\max_{0\le t\le x}\big(L_{\mathcal A}(t)-A(t)\big)
=\big(\max(0,2\lambda-\theta)+o(1)\big)u(x).
\tag{M2}
$$

At $\theta=2\lambda$ we construct two examples with asymptotically identical counts for **each** admissible tuple in the ranges specified below. In one example the running maximum in (M2) is eventually constant, while in the other it tends to infinity.

The distribution estimates shared by these examples are as follows. Fix an integer $k\ge1$, a constant $C>0$ and $0<\epsilon<1$. Let $I\subset[X,2X]$ be any interval of length at least $X^\epsilon$. Take primitive integer linear forms

$$
F_i(n)=a_i n+b_i,\qquad 1\le a_i\le(\log X)^C,\quad |b_i|\le(\log X)^C,\quad 1\le i\le k
$$

with distinct slopes or shifts, and assume $a_i b_j-a_j b_i\ne0$ for $i\ne j$. Let $\nu(p)$ be the number of roots of $\prod_i F_i$ modulo $p$. For admissible tuples, meaning $\nu(p)<p$ for every prime, put

$$
\mathfrak S(F)=\prod_p (1-\nu(p)/p)(1-1/p)^{-k}.
$$

Uniformly over these choices, the number $C_{\mathcal A}(F,I)$ of integers $n\in I$ for which every $F_i(n)$ belongs to $\mathcal A$ satisfies

$$
\frac{\mathfrak S(F)|I|}{(\log X)^k(\log\log X)^{2(k-1)}}
\ll_{k,C,\epsilon} C_{\mathcal A}(F,I)
\le(1+o(1))\frac{\mathfrak S(F)|I|}{(\log X)^k}.
\tag{M3}
$$

For inadmissible tuples this count is zero for sufficiently large $X$. The upper bound in (M3) is an asymptotic equality for every admissible tuple without a relation

$$
F_i=2^d F_j-a,\qquad d\ge1,\qquad 0\le a<2^d
\tag{M4}
$$

as an identity in $n$ with integers $d,a$. In particular the model has the usual asymptotic count in each fixed reduced residue class, by taking $k=1$. For fixed $m<k$, requiring all of any $m$ prescribed forms from an admissible $k$-tuple already gives $\gg |I|/\log^k X$ occurrences. This includes the kind of lower bound on the union of prime pairs in the fixed family $2^i n+1$ used in Note 15, §5.

Thus even the sharp upper estimates and near-order lower estimates in (M3), together with the asymptotic formula for tuples free of (M4), do not force any positive lower limit for $H_{\mathcal A}/u$. They also allow that lower limit to exceed $2\log 2$. This tests these particular inputs only. It does not rule out using additional arithmetic information about the primes.

## 2. Construction with prescribed one-point probabilities

For $n$ above a sufficiently large threshold $n_0$ put

$$
z_n=(\log n)^{1/3},\quad P(z)=\prod_{p\le z}p,\quad
V(z)=\prod_{p\le z}(1-1/p),\qquad
t_n=\frac{\mathbf 1_{(n,P(z_n))=1}}{V(z_n)\log n}.
$$

All products indexed by $p$ are over primes. We use the classical Mertens product bound $V(z)^{-1}\ll\log z$ and Chebyshev's bound $\log P(z)\ll z$. In particular $t_n\ll\log\log n/\log n$. Define

$$
\eta_n=\frac{\lambda}{\log\log n}\left(\theta+\frac1{\log\log n}\right),\qquad
\mathcal R(n)=\{\lceil n/2^d\rceil:1\le d\le \lfloor3\log_2\log n\rfloor\}.
$$

For a second version when $\theta=2\lambda$, multiply $\eta_n$ by $1-2\log\log\log n/\log\log n$. Use the modified $\eta$ everywhere in that construction.

Take $n_0$ large enough that $0<\eta_n<1$ and the integers in $\mathcal R(n)$ are smaller than $n$. Set $s_n=0$ for $n<n_0$ and define recursively

$$
s_n=\frac{t_n}
{\eta_n+(1-\eta_n)\prod_{q\in\mathcal R(n)}(1-s_q)}.
\tag{M5}
$$

These are valid probabilities with $t_n\le s_n\le2t_n$ and $s_n=t_n(1+o(1))$. Indeed assuming the upper bound at earlier indices, the sum of $s_q$ over the at most $O(\log\log n)$ predecessors is $O((\log\log n)^2/\log n)$ since $q\ge n/(\log n)^3$. Thus the denominator is at least $1/2$ by taking $n_0$ sufficiently large and tends to one.

Use independent Bernoulli variables $B_n,C_n$ of means $s_n,\eta_n$, respectively, with $B_n=0$ below $n_0$. Include $n\ge n_0$ in $\mathcal A$ exactly when

* $B_n=1$, and
* either $C_n=1$ or $B_q=0$ for every $q\in\mathcal R(n)$.

All tests use the independent proposals $B_q$, without recursively consulting the final set. Equation (M5) gives $\mathbb P(n\in\mathcal A)=t_n$. Since $2\le z_n$, the set contains only odd numbers.

## 3. Uniform tuple counts

For a given tuple and $n\in I$, let $r(n)$ count the indices $i$ for which $\mathcal R(F_i(n))$ contains another of the prescribed values $F_j(n)$. These values are distinct for large $X$ by the coefficient bounds, and $0\le r(n)\le k-1$. For such a forced index the coin $C_{F_i(n)}$ must equal one. Conversely, if all prescribed proposals and the forced coins are one, it suffices that all outside proposals in the predecessor sets be zero. Their total mean is $O_k((\log\log X)^2/\log X)$. By independence,

$$
\mathbb P(F_i(n)\in\mathcal A\ \text{for all }i)
=(1+o(1))\,\eta_X^{r(n)}\prod_{i=1}^k t_{F_i(n)}.
\tag{M6}
$$

Here and below the definitions of $\eta$ and $z$ extend to real arguments. The replacement of the individual $\eta$ by $\eta_X$ is uniform since each $\log F_i(n)=\log X+O_C(\log\log X)$. A forced predecessor entails (M4) at that integer $n$, with $2^d\le (\log F_i(n))^3$. If the leading coefficients did not agree in (M4), the nonzero integer coefficient of $n$ would give a contribution of size at least $X$, while the constant terms are bounded by a fixed power of $\log X$. Thus it must be an identity.

To average the product on the right of (M6), bracket all cutoffs $z_{F_i(n)}$ between $z_-=(\log(X/2))^{1/3}$ and $z_+=(\log(4X(\log X)^C))^{1/3}$. Their difference is $o(1)$, so $V(z_-)/V(z_+)=1+o(1)$. For either common cutoff $z$, the Chinese remainder theorem gives

$$
\#\{n\in I:(\prod_i F_i(n),P(z))=1\}
=|I|\prod_{p\le z}(1-\nu(p)/p)+O(P(z)).
$$

The product is at least a constant depending on $k$ times $(\log z)^{-k}$ for admissible tuples. This follows by comparing $1-k/p$ with $(1-1/p)^k$ for $p>2k$ and bounding the remaining finitely many factors directly. The error is negligible since $P(z)=X^{o(1)}$.

The truncated singular product is $(1+o(1))\mathfrak S(F)$ uniformly. Indeed $\nu(p)=k$ unless $p$ divides

$$
\Delta=\left(\prod_i a_i\right)\prod_{i<j}(a_i b_j-a_j b_i).
$$

The ordinary tail factors are $1+O_k(p^{-2})$. For exceptional primes above $z$ the sum of reciprocal primes is at most $\log|\Delta|/(z\log z)=o(1)$. This argument also shows
$1\ll_k\mathfrak S(F)\ll_{k,C}(\log\log X)^k$.
Bracketing by the common cutoffs now gives

$$
\sum_{n\in I}\prod_i t_{F_i(n)}
=(1+o(1))\mathfrak S(F)|I|/(\log X)^k .
\tag{M7}
$$

For inadmissible tuples the obstructing prime is at most $k$ by primitivity, so all those tests fail. Equations (M6)–(M7) give (M3) in expectation. When $r(n)=r$ throughout the interval, we have more precisely an asymptotic with multiplier $\eta_X^r$ on the right of (M7).

We record why these estimates hold simultaneously for a deterministic realization. Take first $X=2^j$ and allow intervals in $[X,4X]$, enlarging $z_+$ to use $8X$ in place of $4X$ above. Join two indices $n$ whenever their tests share one or more underlying random variables. Each test involves $O_k(1+\log\log X)$ variables. A given proposal at $q$ can occur as a predecessor for at most $O_k((\log X)^3)$ tests, since each form is increasing with integer slope and

$$
2^d(q-1)<F_i(n)\le 2^dq,\qquad 2^d\le O((\log X)^3).
$$

Sum the geometric series over $d$. Direct uses of a given variable occur at most $k$ times. Greedy coloring therefore partitions the tests into $J\ll_k(\log X)^4$ classes of mutually independent variables, for large enough $X$ depending on $C$.

For any fixed integer $B>0$, Hoeffding's inequality in each class with deviation threshold $|I|/(J\log^B X)$ gives total failure probability at most

$$
2J\exp\left(-c|I|/(J^2\log^{2B}X)\right)
$$

for deviation of the full sum from its expectation by more than $|I|/\log^B X$. There are $O(X^2)$ choices of integer intervals and only $(\log X)^{O_{k,C}(1)}$ choices of forms. The resulting probabilities are summable over dyadic $X$. By Borel–Cantelli and countable intersection we may fix one realization with these bounds for all positive integers $k,B,C$ and rational $\epsilon\in(0,1)$. This implies the asserted estimates for all real scales and parameters by using the dyadic range containing $[X,2X]$, increasing $C,B$ and decreasing $\epsilon$ if needed. Rounding interval endpoints changes the estimates by $O(1)$. In particular the constant-$r$ asymptotic above holds uniformly.

We also need a two-term expansion for the one-point count. On any dyadic range $[X,2X]$, $z_n$ changes past at most one prime for large $X$. Subdivide there. On each piece $V(z_n)^{-1}\mathbf 1_{(n,P(z_n))=1}$ has mean one over each full period, with partial-sum discrepancy $O(P(z_n)/V(z_n))=X^{o(1)}$. Partial summation against $1/\log n$ and the concentration estimate with $k=1$, $F_1(n)=n$, give, for every fixed $B$,

$$
A(x)=\operatorname{li}(x)+O_B(x/\log^B x).
\tag{M8}
$$

Indeed sum over dyadic ranges down from $x$ using the uniform interval estimate for the entire range at each step, and bound the initial segment through $\sqrt x$ trivially. An additive constant in the normalization of $\operatorname{li}$ is immaterial.

## 4. The leading constant for the nonleaves

Put $L=\log x$, $\ell=\log L$, and

$$
B_*=\left\lfloor\log_2 (L/\eta_x)\right\rfloor .
$$

In layer $b\ge2$, write $Y=x/2^b$. A nonleaf with odd cofactor $q$ has at least one witness

$$
r=2^d q-a\in\mathcal A,\qquad 1\le d<b,\quad 1\le a<2^d,\quad a\ {\rm odd}.
$$

This criterion follows by nesting the intervals. A smaller endpoint divided by its own layer width must lie strictly between $2^d(q-1)$ and $2^d q$, and conversely every odd integer in this open interval gives a nested dyadic interval if it belongs to $\mathcal A$.

For $b\le B_*$, each pair of forms $q,2^d q-a$ has one forced index throughout $\sqrt x<q\le Y$, since $2^{B_*}\le L^{3/2}$ for sufficiently large $x$. By (M6)–(M7) and concentration, the number of pairs of members of $\mathcal A$ through $q\le Y$ equals

$$
(1+O(1/\ell))\,\eta_x\frac{Y}{L^2}\,\mathfrak S(q,2^d q-a)
\tag{M9}
$$

uniformly in these choices. To justify the scale, sum the dyadic intervals from $Y$ down through $Y/L^{10}$, on which the logarithm is $L+O(\ell)$ and the ratio of the corresponding $\eta$ to $\eta_x$ tends uniformly to one. The remaining shorter prefix costs $O(Y/L^{10})$ trivially. To check the displayed error, in these intervals the relative errors from the proposal corrections, the outside proposals and the replacement of logarithms and $\eta$ are $O(\ell^2/L)$ for either version. Bracketing and the tail of the singular series cost $O(L^{-1/3})$ by §3, and we can use concentration with $B=10$. All are $O(1/\ell)$ or smaller. These estimates also hold for admissible triples with constant $r$, using $\eta_x^r$ and $L^3$ in place of $\eta_x$ and $L^2$.

For these pairs the singular series is

$$
2C_2\prod_{\substack{p\mid a\\p>2}}\left(1+\frac1{p-2}\right),\qquad
C_2=\prod_{p>2}\left(1-\frac1{(p-1)^2}\right).
$$

At $2$ there is just one forbidden residue. An odd prime has two forbidden residues unless it divides $a$, when it has one. The mean of the product after $2C_2$ over positive odd $a<2^d$ tends to $1/C_2$ as $d\to\infty$. To see this, expand over odd squarefree divisors $v$ with coefficient $\prod_{p\mid v}(p-2)^{-1}$. The fraction divisible by $v$ tends to $1/v$ and is bounded by $2/v$. The dominating series converges, with sum before the factor two equal to $\prod_{p>2}(1+1/(p(p-2)))=1/C_2$.

More precisely, writing $c_v$ for the coefficient of the odd squarefree divisor $v$, we have $\sum c_v/\sqrt v<\infty$ by the Euler product. Thus the error in the mean is $O(2^{-d/2})$. For $v\le 2^d$ the rounding error in the fraction is $O(2^{-d})$, and the tail is bounded by $2^{-d/2}\sum c_v/\sqrt v$. The singular series summed over offsets is therefore $2^d+O(2^{d/2})$. Summing next over $1\le d<b$ gives $2^b+O(2^{b/2})$. By (M9) the multiplicity count through $B_*$ equals
$$
\eta_x u(x)(B_*+O(1)). \tag{M10}
$$
Here $B_*=O(\ell)$, so the accumulated relative errors in (M9) fit the stated bound.

The layers after $B_*$ cost
$$
\sum_{b>B_*}A(x/2^b)\ll x/(2^{B_*}L)+\sqrt x\ll \eta_x u(x).
$$
Use (M8) up to $2^b\le\sqrt x$ and count integers thereafter. Conversely, a repeated witness in a layer through $B_*$ requires the three forms $q,2^dq-a,2^eq-a'$ to be in $\mathcal A$. Distinct witnesses correspond to nonproportional forms since all offsets are odd. Both of the two larger values have $q$ as a forced predecessor above $Y/L^{10}$, giving $r=2$. Thus each admissible triple costs
$$
O\left(\eta_x^2\mathfrak S(F)Y/L^3+Y/L^{10}\right),
$$
while only the second term is needed for inadmissible triples.

For each fixed $d\le e$ the sum of these triple singular series over the allowed distinct witnesses is $O(2^{d+e})$. Indeed the exceptional primes divide $2aa'|a'-2^{e-d}a|$. With $F_0(t)=t/\varphi(t)$, each singular series is bounded by a constant times
$$
F_0(a)^3 F_0(a')^3 F_0(|a'-2^{e-d}a|)^3,
$$
by the local factors in §1, as the ordinary factors away from these primes are at most one. Apply the ninth moment and Hölder argument of [Note 15, §2](15-pairs.md). Explicitly, each positive value of $|a'-2^{e-d}a|$ is at most $2^e$ and occurs at most $2^{d+1}$ times, and $\sum_{t\le R}F_0(t)^9\ll R$ by expanding an Euler product. Each of the three ninth-moment sums over offsets is $O(2^{d+e})$.

Summing over depths and layers bounds the number of ordered repetitions by
$$
\ll x\,2^{B_*}(\eta_x^2/L^3+1/L^{10})\ll \eta_x u(x).
$$
Subtracting this from the multiplicity count gives a lower bound on the number of nonleaves. The upper estimate follows from (M10) and the tail. Consequently
$$
H_{\mathcal A}(x)/u(x)=\eta_x\left(\frac{\ell-\log\eta_x}{\lambda}+O(1)\right). \tag{M11}
$$
This proves (M1) for both choices of $\eta$. Finally (M8) gives
$$
D_{\mathcal A}(x)=\sum_{b\ge1}A(x/2^b)
=A(x)+2\lambda u(x)+O(u(x)/L).
$$
Indeed expand the logarithmic integral to two terms for $b\le(\log_2 x)/2$, using $\sum b/2^b=2$ and $\sum b^2/2^b<\infty$. The remaining tail is $O(\sqrt x)$. Subtracting (M1) and taking the running maximum yields (M2) by eventual monotonicity of $u(x)$ and inclusion of the zero endpoint.

## 5. Two outcomes at the same critical value

For $\theta=2\lambda$, (M11) gives
$$
H_{\mathcal A}(x)/u(x)=2\lambda\left(1\pm\frac{\log\ell}{\ell}+O(1/\ell)\right),
$$
with plus for the original probabilities and minus for the modified ones. Indeed $-\log\eta_x=\log\ell+O(1)$ in both cases. Thus $L_{\mathcal A}(x)-A(x)$ is eventually negative in the first construction and is asymptotic to $2\lambda u(x)\log\ell/\ell$ in the second. The running maximum is respectively eventually constant and unbounded.

The counts of every admissible tuple in (M3) have ratio $1+o(1)$ between these two examples, uniformly for the displayed ranges with fixed $k,C,\epsilon$. This follows from (M6) term by term, as the forced index sets are identical and the two $\eta_X$ have ratio tending to one. The uniform concentration errors are relatively negligible by (M3). An asymptotic comparison at this precision can therefore miss the sign at the critical value. This conclusion is confined to the dyadic interval model.
