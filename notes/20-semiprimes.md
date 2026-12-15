# 20. Long semiprime chains exist even in the terminal window

Here $X$ tends to infinity, $L=\log X$, and all chains are strict. For a set of positive integers $A$ let $f(A)$ denote the largest cardinality of a subset with strictly increasing totients in numerical order. Define

$$
\mathcal P_X(Y)=\{pq\in[X,2X]:p>q>Y,\ p,q\text{ prime}\}.
$$

**Theorem (working proof).** We have the order of magnitude

$$
f(\mathcal P_X(2X^{1/6}))\asymp X^{5/6}/L.
\tag{20.1}
$$

If both factors must lie in $[\sqrt X,\sqrt{2X}]$, the maximum lies between $C_1 X^{5/6}/L^{4/3}$ and $C_2 X^{5/6}/L$ for absolute positive constants. Moreover for some $x\in[X,2X]$ there is a strict block ending at $x$ with

$$
c_i\in((\sqrt x-1)^2,x],\qquad
k\gg X^{1/3}/L^{4/3},\qquad x-\varphi(c_1)\asymp\sqrt X. \tag{20.2}
$$

The block in (20.2) can even be chosen to have **negative** weight. Thus large numbers of terms in terminal windows can occur without violating the prime bound. This is asymptotic and gives no numerical threshold for any fixed finite range. A uniform bound $k\ll_\varepsilon h x^{-\gamma+\varepsilon}$ for all short blocks as in [Note 19](19-adjacent.md) must have $\gamma\le 1/6$. This restriction need not apply to a bound only for positive blocks.

## 1. An averaged count of two nearby products

We will use a consequence of the upper-bound sieve for four linear forms. Consider prime pairs $(p,q)$ and $(p+r,q-s)$ with $p>q$, $q\le2\sqrt X$, $r=s+m$ and

$$
1\le m\le B,\qquad S\le s<2S,\qquad 0<|d|=|rq-sp-rs|\le H.
$$

Suppose $X^{1/12}\le B\le C H$, $H\le X^{1/4}$, $1\le S\le X^{2/5}$, with $C$ fixed. Count only pairs for which $q-s>s$, $q-s>4$ and $p>r$. Set $d=rq-sp-rs$. The number of quadruples $(p,q,m,s)$ is

$$
\ll_C \frac{\sqrt X\,HB}{L^4}. \tag{20.3}
$$

To see this write $g=(m,s)=(r,s)$ and $d=g e$. For fixed $m,s,e$ all solutions are

$$
q=q_0+(s/g)n,\quad p=p_0+(r/g)n,\quad 1\le n\ll\sqrt X g/s,
$$

taking $-s/g<q_0\le0$ in its residue class. The four forms $q,q-s,p,p+r$ have slopes $s/g,s/g,r/g,r/g$. Put $A=rs/g$. The absolute determinants of pairs of forms are $s^2/g,r^2/g,|e|,|e|,|A-e|,|A+e|$ in some order. If there is a counted tuple each form is primitive, since its prime value exceeds its slope. The values are distinct and a vanishing determinant would force two primitive forms with positive slope to agree. They are admissible too. For primes above four the product of primitive linear forms excludes at most four residues, and for smaller primes the tuple itself witnesses admissibility.

Write $F(t)=|t|/\varphi(|t|)$ for nonzero integers. By [Ford, *Sieve methods*, Theorem 2.5](https://ford126.web.illinois.edu/sieve2023.pdf#page=19) the count for fixed $m,s,e$ is at most a constant times

$$
\frac{\sqrt X\,g}{s L^4}
\big(F(s) F(r) F(e) F(A-e) F(A+e)\big)^4. \tag{20.4}
$$

Indeed $\sqrt X g/s\gg X^{1/10}$ and all primes dividing the product of slopes and determinants divide $sre(A-e)(A+e)$. Zero determinants are omitted throughout.

For fixed $b,\eta>0$ the average of $F(t)^b$ over any interval of length at least $X^\eta$ inside $[-X^3,X^3]$, omitting zero, is $O_{b,\eta}(1)$. Expand the product over primes dividing $t$ with factors $1+c_p$, where $c_p=(1-1/p)^{-b}-1=O_b(1/p)$. The main average is bounded by $\prod_p(1+c_p/p)$ and the end error before division by length is $O(\prod_{p\le X^3}(1+c_p))=(\log X)^{O_b(1)}$ by Mertens' estimate. The same product gives a pointwise polylogarithmic bound.

For $g\le\sqrt H$, Hölder's inequality with the last three factors and the average for $b=12$ bounds the sum of their fourth powers multiplied together over $|e|\le H/g$ by $O(H/g)$. We can therefore bound this part by

$$
\ll \frac{\sqrt X\,H}{L^4}\sum_{S\le s<2S}\frac{F(s)^4}{s}\sum_{m\le B}F(s+m)^4
\ll \frac{\sqrt X\,HB}{L^4}.
$$

The outer mean bound holds for all $S\ge1$ by the same product argument with scale $2S$. For larger $g$ use the pointwise bound in (20.4) and $\#\{e:0<|e|\le H/g\}\le 2H/g$. The extra logarithms are absorbed since

$$
\sum_{s\asymp S}\frac1s\sum_{\substack{m\le B\\(m,s)>\sqrt H}}1
\ll \sum_{d>\sqrt H}\frac{B}{d^2}\ll B/\sqrt H.
$$

Here $s\asymp S$ denotes the specified dyadic interval. This proves (20.3).

## 2. Global upper bound

Take $W=X^{1/6} L$ and first keep $q>2W$. Remove $p-q\le D=\sqrt X/W$ at cost $O(\sqrt X D)$ by counting integers. The coordinates $u=pq$ and $v=(p-1)(q-1)$ have spans $O(X)$, so at most $O(X/W)$ steps of the remaining chain have a coordinate change greater than $W$.

For the close steps apply the orientation of [Note 19, §2](19-adjacent.md). We have $1\le m\le W$, $s\ll W^2$, $0<|d|\le W$. Also $p>r$ for large $X$ since $r\ll W^2$ and $p\ge\sqrt X$. From $m(q-s)=s(p-q+s)+d$ we have $q-s\ge(sD-W)/W>s$ for large $X$. Thus (20.3) with $B=H=W$ applies. Summing over $O(L)$ dyadic ranges of $s$ bounds the close steps by

$$
O(\sqrt X\, W^2/L^3)=O(X^{5/6}/L).
$$

Now consider separately the subsequence with $2X^{1/6}<q\le2W$. It consists of $O(W^2)$ runs of constant $q$. Indeed for two successive terms with $q\ne q'$ and $t=p+q=u-v+1$,

$$
(p-q')(q-q')=u-u'-q'(t-t').
$$

The left side has magnitude $\gg X/W$ since $p\ge X/(2W)$, forcing $|\Delta u|+|\Delta v|\gg X/W^2$. Sum the spans. In each run of $p$-span $P\ge X^{1/4}$ there are $O(P/L)$ terms by [Brun–Titchmarsh, Ford, Theorem 2.7](https://ford126.web.illinois.edu/sieve2023.pdf#page=21). The product spans $qP$ of the runs are disjoint, so their sum is $O(X)$. Shorter runs together cost $O(W^2 X^{1/4})$. These estimates give the upper bound in (20.1). Its lower bound follows by fixing a single prime $2X^{1/6}<q<3X^{1/6}$ and taking all primes $p$ in $[X/q,2X/q]$, using the prime number theorem.

## 3. A construction with both primes near the square root

Fix a small absolute $c>0$ and now put

$$
D=cX^{1/3}L^{2/3},\qquad H=D^2/\sqrt X.
$$

Partition $[\sqrt X,\sqrt{2X}]$ into $O(\sqrt X/D)$ intervals of width at most $D$. Take each pair of distinct primes $p>q$ in a common interval. By Cauchy–Schwarz applied to the prime counts and the prime number theorem, the number of products is $\gg\sqrt X D/L^2$. Unique factorization makes the products distinct.

Call two products in this collection conflicting if their distance is at most $H$. Orient a conflict with increasing larger prime. As $H=o(\sqrt X)$ the smaller prime decreases. Write the two pairs as in Section 1. We have $s\le D$ and $m\ge0$ since $m(q-s)=s(p-q+s)+d$ and $|d|\le H<q-s$.

If $m=0$ then $s(p-q+s)\le H$, giving $O(\sqrt X H\log X)$ conflicts even for integer factors. Otherwise

$$
1\le m\ll sD/\sqrt X+H/\sqrt X,
$$

so $s\gg\sqrt X/D$ and $m\ll sD/\sqrt X$. Apply (20.3) on dyadic ranges $S\le s<2S$ with $B=C_1 SD/\sqrt X$ if $B\ge X^{1/12}$, using a sufficiently large absolute $C_1$. These ranges cost $O(D^2H/L^4)$ in total since $B\ll H$ and $B$ grows geometrically.

For the smaller ranges fix $m,s$ and $e$. The same progression as in Section 1 costs $O(\sqrt X g/s)$ trivially, and summing over $e$ gives $O(\sqrt X H/s)$. Thus these ranges together cost $O(\sqrt X H X^{1/12}L)$, negligible compared with $\sqrt X D/L^2$. In all applications in this section $q-s\ge\sqrt X$ and $r,s\le D$.

The ratio of the main conflict bound to the lower bound for the number of products is $O(D^3/(XL^2))=O(c^3)$, with absolute constants independent of $c$. Take $c$ small enough, then $X$ sufficiently large. Deleting one endpoint of every conflicting pair leaves $\gg X^{5/6}/L^{4/3}$ products. They form a strict chain since

$$
\varphi(n)=(\sqrt n-1)^2-(\sqrt p-\sqrt q)^2,\qquad
0\le(\sqrt p-\sqrt q)^2\le H/4.
$$

The derivative of $(\sqrt n-1)^2$ exceeds $1/2$ in this range. The remaining products are spaced by more than $H$.

## 4. Many large clusters can lose to the primes

Divide $[X,2X]$ into strips of length $\sqrt X/4$ with a possible shorter final strip. Each has $O(\sqrt X/H)$ surviving terms by spacing. For the strip starting at $b$ let $t=\lceil b-3\sqrt b/2\rceil$. Every surviving term in the strip has totient below $t$ and is greater than $t+\sqrt t$ when $X$ is large.

Taking the loss parameter $0.01$ in the theorem below, there is an absolute $d>0$ such that, apart from $O(X^{0.08})$ strips, the interval $(t,t+\sqrt t]$ contains at least $d\sqrt X/L$ primes by [Järviniemi, Theorem 3.2](https://arxiv.org/pdf/2212.10965#page=11). Indeed the starts have separation $\gg\sqrt X$, hence splitting periodically into a fixed number of classes makes the closed intervals disjoint. Two dyadic ranges cover the starts. The exceptional strips hold $o(X^{5/6}/L^{4/3})$ terms by the spacing bound.

Some remaining strip therefore holds $\gg X^{1/3}/L^{4/3}$ terms. They lie in the required terminal window at their last term $x$. The first totient differs from $x$ by $\asymp\sqrt X$ by the formula in Section 3. The strip contains only $O(\sqrt X/H)=o(\sqrt X/L)$ terms, so the primes in the indicated interval alone force strictly negative weight. This proves (20.2).

The construction explains why counting a fixed number of terminal terms cannot settle the asymptotic question on its own. It leaves open the possibility of exceptional windows with very few primes.
