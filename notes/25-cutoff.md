# 25. Cumulative counts allow a larger dyadic cutoff

This AI-assisted working proof strengthens the stabilization result in [Note 6](06-long-blocks.md). The distinction is that a newly allowed layer can only contribute from its starting point onwards. Keeping track of that starting point in cumulative counts gives an extra $\log\log n$ in the numerator of the cutoff. We also determine a smaller correction at the transition for this counting argument. No prime-pair lower bound is assumed.

Write
$$
\lambda=\log 2,\qquad a=\log(2\lambda),\qquad C_0=a+\lambda,
\qquad \beta_0=5+\lambda-2a .
$$
All logarithms are natural. For fixed real $H,\alpha,\beta$ put
$$
G(U)=U+2\log U-H+\frac{\alpha(\log U)^2+\beta\log U}{U}.
$$

**Theorem.** Let $\mathcal T$ contain all primes. For all sufficiently large members $n=2^jp$ with $j\ge1$ and $p$ an odd prime require
$$
2^j\le G(\log n)/(2\lambda). \tag{25.1}
$$
Any of the following three choices works.

* $H>C_0$.
* $H=C_0$ and $\alpha<1$.
* $H=C_0$, $\alpha=1$ and $\beta<\beta_0$.

With no further restrictions on $\mathcal T$, the strict maximum satisfies
$$
0\le f_{\mathcal T}(N)-\pi(N)\ll_{\mathcal T,\varepsilon}N^{1139/2700+\varepsilon}.
$$
If in addition $\mathcal T$ omits all sufficiently large products $pq$ of two primes with $p\le q$ and $p>(pq)^{0.475}$, including squares, the excess is eventually constant. Beyond some $B$, every maximizing chain is an optimal chain through $B$ followed by all subsequent primes through the cutoff. Removing the composites through $B$ gives exact equality for every $N\ge2$. The argument gives no usable value of $B$.

For example one can take $H=C_0,\alpha=1,\beta=5$. The cutoff in [Yi Yu's preprint](https://aixiv.online/abs/2612.00183) and Note 6 has numerator $U+\log U-H$ with $H>C_0$. The comparison here concerns the dyadic terms. Yu also imposes conditions on the other cofactors.

## 1. From a cumulative bound to the chain

Let $A(x)$ count every $2^jp\le x$ satisfying (25.1), with all dyadic terms allowed in a fixed initial range. Choose the finite initial range large enough to include all exceptional dyadic terms of $\mathcal T$ and so that $G$ is increasing afterwards. Beyond that range $A$ counts every eligible term, even ones absent from $\mathcal T$. Changing finitely many initial choices costs $O(1)$. Every fixed layer is eventually present. In particular $A(x)\sim\pi(x)$, by retaining any fixed number of layers for the lower bound and using [Note 3](03-envelope.md) for the full count from above.

We will show
$$
A(x)\le\pi(x)-c\,\frac{x\log\log x}{\log^4 x} \qquad (x\text{ sufficiently large}) \tag{25.2}
$$
for some $c>0$. First see why this suffices. Use the notation of [Note 5](05-short-blocks.md) for a nonempty block of $k$ selected composites ending at $x$, writing $z$ for its first totient and $h=x-z$.

Suppose $z<x/2$. No selected term in $(z,2z]$ can be dyadic, since $\varphi(2^jp)<2^jp/2$. On this interval the comparison table of Note 3 therefore gives an upper bound $0.6(\pi(2z)-\pi(z))+O(x^{1-\kappa})$ on the count, with $\kappa=10^{-5}$. On $(2z,x]$ use [Note 2](02-local.md) in dyadic ranges as in that table. A full cell containing only dyadic terms after deletions is bounded by the increment of $A$. A sparse cell also fits that increment because even the first two layers contribute $(3/4+o(1))W/\log X$ on each such cell of width $W=X^{0.98}$, by the same short-interval prime number theorem. There are no selected primes in the block. Boundary cells and deletions cost $O(x^{1-\kappa})$ in all. It follows that
$$
k-\pi(x)+\pi(z)
\le A(x)-\pi(x)+0.6\pi(2z)+0.4\pi(z)-A(2z)+O(x^{1-\kappa}).
$$
The terms involving $z$ have bounded sum from above since $A(2z)\sim2\pi(z)$ as $z\to\infty$. Thus (25.2) makes this weight negative for all sufficiently large $x$.

For $x^{0.525}\le h\le x/2$ use Note 5. For $h<x^{0.525}$ use the total positive weight bound in [Note 23](23-average.md). These estimates and disjointness prove the first claim. Under the additional exclusion the last case is impossible for large $x$ by the least prime factor bound in Note 5. Choose $B$ so that all blocks ending above $B$ have negative weight. After replacing a selected $1$ by $2$ if necessary, a maximizing chain cannot have any such block. Replacing the block by the primes in its interval would give a longer chain. Thus its terms above $B$ are primes, all of which must be included since they follow every possible prefix. Reversing the replacement does not affect this conclusion for $B\ge2$. This proves stabilization and the deletion assertion.

## 2. Expansion of the cumulative bound

Let $D=2^J$ be the largest power of two satisfying (25.1) at $x$, and set
$$
t=2\lambda D,\quad U=\log x,\quad \ell=\log t,\quad v=\log D=\ell-a,\quad
s=U-t+\ell,\qquad V=G^{-1}(t).
$$
Use the eventually increasing inverse. The last layer starts at $y=e^V$, so $V\le U<G^{-1}(2t)$. For large $t$ this implies $t-O(\ell)\le U\le 2t$, and
$$
V=t-2\ell+H+\frac{-\alpha\ell^2+(4-\beta)\ell-2H}{t}
+O(\ell^3/t^2). \tag{25.3}
$$
Substitute into $G$ and use $G'=1+O(1/t)$ near $t$. In particular $s\ge-\ell+O(1)$.

Let $S_J(x)=\sum_{j=1}^J\pi(x/2^j)$. We have
$$
A(x)=S_J(x)-\pi(y/D)+O\big((1+\ell)e^{t/2+O(1)}\big). \tag{25.4}
$$
Indeed all earlier layers start by $\exp(G^{-1}(t/2))$ apart from bounded initial choices. Removing the prime 2 in each layer and the possible rounding of the last starting point together cost $O(J+1)$. This error is negligible compared with $x/U^m$ for any fixed $m$.

Normalize by $2\lambda x/U^3$. The expansion for the full layers is
$$
\begin{aligned}
R&=\frac{S_J(x)-\pi(x)}{2\lambda x/U^3}\\
&= U+3\lambda+2+\frac{13\lambda^2+9\lambda+6}{U}\\
&\quad-\frac{U^2+(v+2\lambda+1)U+v^2+(4\lambda+2)v+6\lambda^2+4\lambda+2}{t}
+O(\ell^3/t^2). \tag{25.5}
\end{aligned}
$$
To check this, expand $\pi(x/2^j)$ in units of $x/2^j$ by the prime number theorem with remainder, e.g. [Johnston and Yang, Corollary 1.3](https://arxiv.org/pdf/2204.01980#page=2), and integration by parts. With $b=j\lambda$ the terms are
$$
\frac1U+\frac{b+1}{U^2}+\frac{b^2+2b+2}{U^3}
+\frac{b^3+3b^2+6b+6}{U^4}
+O((1+b)^4/U^5).
$$
The expansion is uniform for $j\le J$. Extend only the polynomial sums with weights $2^{-j}$ to infinity and subtract their tails. The moments of orders $0,1,2,3$ are $1,2,6,26$. In a tail use $j=J+i$ and $2^{-J}=2\lambda/t$. The cubic tail costs $O(\ell^3/t^2)$ after normalization. This gives (25.5).

## 3. The transition and the size of the margin

Throughout the entire range, simplification of (25.5) gives
$$
R=2+3\lambda+(U/t)(-s-1+a-2\lambda)+O(\ell^2/t).
$$
Thus for $s$ larger than a sufficiently large fixed constant $K$, the full layers already have a negative normalized margin bounded away from zero. For $-\ell+O(1)\le s\le K$ the normalized cost of the missing part of the last layer is
$$
P=\frac{\pi(y/D)}{2\lambda x/U^3}
=e^{H-s}(1+O(\ell^2/t)).
$$
This follows from (25.3) and $P=e^{V-U}U^3(t(V-v))^{-1}(1+O(1/t))$. For $s<-K$ it exceeds $R+1$ on increasing $K$ if necessary, since $R=O(1+|s|)$.

For bounded $s$, put $w=a-s$. Direct substitution of $U=t-v-w$ into (25.5) and the two-term prime number theorem in $P$ give
$$
\begin{aligned}
R-P&=C_0+1-s-e^{H-s}+\frac{A_1(s)-e^{H-s}P_1(s)}t+O(\ell^4/t^2),\\
A_1(s)&=-v^2-(1+2\lambda+w)v+4+5\lambda+7\lambda^2
+(1+2\lambda)w-w^2,\\
P_1(s)&=-\alpha\ell^2+(4-\beta)\ell-3H+3s-a+1.
\end{aligned} \tag{25.6}
$$
For instance, the second term in the expansion of $\pi(y/D)$ supplies the $+1$ in $P_1$. All errors here are uniform on each fixed compact range of $s$.

The first line has leading function $C_0+1-s-e^{H-s}$, maximized at $s=H$ with value $C_0-H$. This proves (25.2) when $H>C_0$. For $H=C_0$ it is at most $-c_K(s-H)^2$ on the compact interval containing $H$. At the maximum the numerator of the correction is
$$
A_1(H)-P_1(H)=(\alpha-1)\ell^2+(\beta-\beta_0)\ell+
3+4\lambda+4\lambda^2+(2+\lambda)a-a^2 .
$$
Its variation in (25.6) is $O_K(\ell^2|s-H|)$ by differentiation. Completing the square absorbs that variation divided by $t$ at cost $O_K(\ell^4/t^2)$. Consequently the normalized difference is bounded above by $-c\ell/t$ for each of the other two parameter choices, proving (25.2).

For the converse **about this count only**, choose $U=t-\ell+H$ along the powers $D=2^J$ tending to infinity. Then $V<U<G^{-1}(2t)$, and (25.4)–(25.6) give $A(x)>\pi(x)$ eventually along this sequence if $H<C_0$, or if $H=C_0$ and either $\alpha>1$ or $\alpha=1,\ \beta\ge\beta_0$. At equality in the last comparison the constant term displayed above is positive. This identifies the transition within the stated three-parameter family for the full count. Nested dyadic intervals can still prevent simultaneous selection of those terms. A surplus in $A$ does not produce a counterexample to Erdős #49.
