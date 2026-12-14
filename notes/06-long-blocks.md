# 6. Long blocks, two restricted results and a conditional bound

This note uses the notation of [Note 3](03-envelope.md) and [Note 5](05-short-blocks.md). For a set $T$ containing all primes, let $f_T(N)$ be the longest strict chain in $T\cap[1,N]$. We separate two sources of difficulty, one involving powers of two and the other involving nearly balanced semiprimes.

**Restricted theorem, unconditional.** Put $\lambda=\log 2$ and fix $H>\lambda+\log(2\lambda)$. Assume that every sufficiently large member of $T$ of the form $n=2^j p$ with $j\ge1$ and $p$ an odd prime satisfies

$$
2^j\le\frac{\log n+\log\log n-H}{2\lambda}. \tag{D}
$$

There are no other restrictions for the first assertion.

1. For each $\varepsilon>0$, $f_T(N)-\pi(N)\ll_{\varepsilon,T}N^{0.558125+\varepsilon}$.
2. If in addition $T$ excludes all sufficiently large semiprimes $n=pq$ with $p\le q$ and $p>n^{0.475}$, including prime squares, then $f_T(N)=\pi(N)+C_T$ eventually, for a nonnegative integer $C_T$. Deleting a finite initial set of composites gives equality for every $N\ge2$.

In particular, in assertion 2 all integers with at least three prime factors counted with multiplicity are allowed apart from (D). Compare [Yi Yu's restricted-cofactor preprint](https://zenodo.org/records/24706106), from which we take the threshold in (D). Our argument uses the separation estimates in Notes 1–2 to allow more general factorizations. No effective numerical value of $C_T$ is provided.

**Conditional theorem for all integers.** Assume the three Hardy–Littlewood prime-pair asymptotics specified in Section 3 below. Then the first assertion holds for the unrestricted $f$. The second holds without (D) if the stated semiprime exclusion is retained. These assumptions are unproved. Neither conclusion establishes the exact conjecture.

## 1. The restricted case

Consider a nonempty composite block with $a=\varphi(c_1)$, $x=c_k$, $h=x-a>x/2$. Apply Note 2 in dyadic ranges up to $x$. In a full cell $(t,t+W]$ contained in $(a,x]$ and belonging to a sufficiently large range $(X,2X]$, set $\ell=\log t$, $W=X^{0.98}$. A sparse cell already falls short of the local prime count by $\gg W/\ell$. There is no pure prime cell with any terms. In a pure $\mathcal D$ cell, let $J$ be the largest allowable layer at $t+W$ under (D). Thus

$$
D_0=2^J\le M=\frac{\ell+\log\ell-H+o(1)}{2\lambda}.
$$

The $o(1)$ here comes from replacing $t+W$ by $t$. Using [Guth–Maynard, Corollary 1.3](https://arxiv.org/pdf/2405.20552#page=2) for all $j\le J=O(\log\ell)$ bounds the count in units of $W/\ell$ by

$$
\sum_{j=1}^J\frac{2^{-j}}{1-j\lambda/\ell}+o(\ell^{-3})
\le 1-\frac1{D_0}+
\frac{\lambda}{\ell}\left(2-\frac{J+2}{D_0}\right)
+\frac{6\lambda^2}{\ell^2}+O(\ell^{-3}).
$$

The bound uses $\sum_{j\ge1}j^2/2^j=6$ and the convergent third moment. Its displayed main part increases as a function of real $D_0\ge2$ with $J=\log D_0/\lambda$, since $(\log D_0+2\lambda)/D_0$ decreases there. Substitution of $M$ gives the upper bound

$$
1-\frac{2\lambda(H-\log(2\lambda)-\lambda)+o(1)}{\ell^2}.
$$

The prime count in the same units is $1+o(\ell^{-3})$. Hence every full cell has a deficit $\gg_H W/\ell^3$. In $(a,x]$ the entire upper half $(x/2,x]$ is available, so the deficits total at least a constant times $x/\log^3 x$. Boundary cells, bounded initial exceptions and the deletions of Note 2 together cost $O_T(x^{1-\kappa})$ with $\kappa=10^{-5}$. Thus all such blocks have negative weight beyond a fixed cutoff.

By Note 5 all remaining positive weights together, apart from a bounded initial contribution, are $O_\varepsilon(N^{0.558125+\varepsilon})$. This proves assertion 1. For assertion 2 the last term of a sufficiently large short block would have to be $x=pq$, $p\le q$ primes, with $x/p\le x-\varphi(x)\le h<x^{0.525}$, contrary to $p\le x^{0.475}$. All blocks ending above some fixed $B$ then have negative weight.

By the exact accounting of Note 5, the optimal total weight is obtained using only blocks ending at or below $B$. Their best collection can be followed by every prime above $B$. Its total weight is $C_T=f_T(B)-\pi(B)$. Deleting composites at or below $B$ leaves only negative-weight blocks and the primes. This proves assertion 2.

## 2. A sufficient untruncated estimate

For all integers, suppose for a fixed $c>0$ that

$$
L(x)\le\pi(x)-c\,x/\log^2x \qquad (x\text{ sufficiently large}). \tag{L}
$$

A block with $a<x/2$ has no $\mathcal D$ terms in $(a,2a]$ since their totients would be less than $a$. The table in Note 3 on $(a,2a]$ and $(2a,x]$ shows that its weight is at most

$$
L(x)-\pi(x)+0.6\pi(2a)+0.4\pi(a)-L(2a)+O(x^{1-\kappa}).
$$

The three terms involving $a$ sum to a quantity bounded above, since $L(2a)\ge(1.8+o(1))\pi(a)$ while $0.6\pi(2a)+0.4\pi(a)=(1.6+o(1))\pi(a)$. Therefore (L) excludes positive or zero weight for sufficiently large long blocks, and Section 1's conclusions follow without (D).

## 3. Three fixed pair asymptotics suffice for (L)

Let $C_2=\prod_{s>2,\ s\ \mathrm{prime}}(1-(s-1)^{-2})$. For each of the following three forms $g$ assume that the number of primes $q\le z$ with $g(q)$ also prime is $(c_g+o(1))z/\log^2z$.

| $g(q)$ | $c_g$ |
| --- | --- |
| $2q-1$ | $2C_2$ |
| $4q-1$ | $2C_2$ |
| $4q-3$ | $4C_2$ |

These are the usual two-form predictions. At $2$ there is one excluded residue. At odd primes there are two, except that for the last pair there is just one at $3$, doubling its constant.

Dropping $q=2$ costs at most a constant. For a member $2^b q$ of $\mathcal D$ with $2\le b\le5$, the first pair gives a proper subinterval from $2^{b-1}(2q-1)$. When $3\le b\le5$, the second and third pairs give proper subintervals from $2^{b-2}(4q-1)$ or $2^{b-2}(4q-3)$. Thus they witness nonleaves in the formula of Note 3. At a fixed layer the pairwise intersections cost $O(x/\log^3 x)$ by [Ford, Theorem 2.5](https://ford126.web.illinois.edu/sieve2023.pdf#page=19) for the three distinct linear forms including $q$. A nonadmissible triple costs $O(1)$ since a prime dividing the product for every argument must equal one of the prime values. Different layers have distinct endpoints.

Consequently $D(x)-L(x)$ is at least

$$
\left(2 C_2\left(\frac14+4\left(\frac18+\frac1{16}+\frac1{32}\right)\right)+o(1)\right)
\frac{x}{\log^2x}
=\left(\frac{9C_2}{4}+o(1)\right)\frac{x}{\log^2x}.
$$

By the Wallis product $C_2\ge\prod_{k\ge1}(1-(2k)^{-2})=2/\pi$, so $9 C_2/4>2\log 2$. The expansion for $D(x)$ in Note 3 now yields (L). This isolates a finite sufficient prime-pair hypothesis for the long blocks. It is stronger than what the counting argument needs and does not address prime-square windows.
