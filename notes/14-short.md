# 14. Counting short blocks by the sum of the two factors

In the notation of [Note 5](05-short-blocks.md), let $c_1<\cdots<c_k=x$ be a nonempty block of composites with strictly increasing totients. Put $a=\varphi(c_1)$, $h=x-a$ and $w=k-(\pi(x)-\pi(a))$. Write

$$
\gamma=\frac{138}{1549},\qquad
\beta=\frac{57}{100}-\gamma=\frac{74493}{154900}=0.48091026\ldots .
$$

**Theorem (working proof).** For every $\varepsilon>0$, a block with $h<x^{0.525}$ satisfies

$$
k\ll_\varepsilon h x^{-\gamma+\varepsilon}. \tag{14.1}
$$

In any one strict chain through $N$, the total positive weight from such blocks is $O_\varepsilon(N^{\beta+\varepsilon})$. Both assertions are unconditional. The second sharpens the exponent $73/150$ in Note 5.

The main case occurs when the prime factors are close enough that a small change in their product and sum leaves many possible values of the smaller factor. We count possible **sums** in that case. The difference of the factors then has to lie close to a square root determined by the sum.

## 1. The two outer ranges

Take $x$ sufficiently large. By [Note 5, §§2 and 4](05-short-blocks.md), $h\ge\sqrt x$, each term lies in $(x-h,x]$ and is a product $pq$ of primes $p\ge q>x^{0.475}/2$. The squares contribute $O(1+h/\sqrt x)$, which fits (14.1). For $p>q$ put

$$
u=pq,\qquad v=(p-1)(q-1),\qquad t=p+q=u-v+1.
$$

The first two coordinates increase together in $[a,x]$. On any subsequence, a grid in $(u,v)$ of side $1\le W\le h$ therefore visits $O(h/W)$ cells. Use cells open on the left and closed on the right in each coordinate.

**Small differences.** If $p-q\le x^{1/2-\gamma}$ then

$$
\sqrt{x-h}-x^{1/2-\gamma}\le q\le\sqrt x.
$$

The interval has length $O(x^{1/2-\gamma})$ since $h/\sqrt x\le x^{0.025}$. For each $q\asymp\sqrt x$ there are $O(1+h/q)=O(h/\sqrt x)$ choices of $p$. This costs $O(hx^{-\gamma})$.

**Large differences.** For $p-q\ge x^{1/4+2\gamma}$ take $W=x^{1/4+\gamma}$. Split $p,q$ into dyadic ranges $[P,2P)$ and $[Q,2Q)$, so $P\ge Q$, $PQ\asymp x$ and $Q\gg x^{0.475}$. For two points in the same cell of this subsequence with $q\ge q'$,

$$
(p-q')(q-q')=u-u'-q'(t-t')\ll QW.
$$

Since $p-q'\ge p-q$, the $q$ coordinates fit in an interval of length $O(Qx^{-\gamma})$. Enlarge it by one at the lower end if necessary to use an interval $(A,B]$ containing all these coordinates. Its endpoints are comparable with $Q$.

If the horizontal cell is $(U,U+W]$, the count is at most

$$
\sum_{A<q\le B}\left(\left\lfloor\frac{U+W}{q}\right\rfloor-
\left\lfloor\frac{U}{q}\right\rfloor\right).
$$

The main term is $O(Wx^{-\gamma})$. As in Note 5, apply [van der Corput's sawtooth estimate, Laugesen–Liu, Theorem 18](https://archive.ymsc.tsinghua.edu.cn/pacm_download/116/10564-ARKIV-2018-0056-0001-a008.pdf#page=33) at both endpoints. The second derivative of $T/z$ for $T=U,U+W$ is positive, decreasing and comparable with $P/Q^2$. The error is

$$
\ll (B-A)(P/Q^2)^{1/3}+Q/\sqrt P+1
\ll x^{1/3-\gamma}+x^{1/4}\ll W x^{-\gamma},
$$

since $\gamma>1/12$. Summing over cells and factor ranges gives $O(hx^{-\gamma}\log^2 x)$.

## 2. The middle range

Split the remaining differences into intervals $[D,2D)$ starting at $D=x^{1/2-\gamma}$ and doubling, truncating the final interval. Write

$$
D=x^d,\qquad 1/2-\gamma\le d\le 1/4+2\gamma<1/2,\qquad
W=D x^{-\gamma},\qquad R=\frac{D^2}{\sqrt x}.
$$

Here $1\ll W\le R$, $W\le h$ and $R=o(\sqrt x)$, uniformly. Use the grid of side $W$ for this subsequence. In any occupied cell with $U<u\le U+W$ we have $U\asymp x$, and $t$ varies over an interval of length at most $2W$. For each point

$$
F(t)=\sqrt{t^2-4U},\qquad
0\le F(t)-(p-q)=\frac{4(u-U)}{F(t)+p-q}\le 2W/D .
$$

For large $x$ this leaves at most one integer $p-q$ per integer $t$, and the two determine the pair. Also

$$
t-2\sqrt U=\frac{(p-q)^2+4(u-U)}{t+2\sqrt U}\asymp R.
$$

We can use the interval from the least to the greatest occupied sum, so this comparability holds throughout it. Put $s=t-\lfloor 2\sqrt U\rfloor$ and $\theta=2\sqrt U-\lfloor 2\sqrt U\rfloor$. Split the resulting interval into $O(1)$ subintervals $I\subset[M,2M]$ with dyadic $M\asymp R$. Each contains $O(W)$ integers. We must bound the number for which

$$
\|G(s)\|\le 2x^{-\gamma},\qquad
G(s)=2U^{1/4}\sqrt{s-\theta}\sqrt{1+\frac{s-\theta}{4\sqrt U}},
$$

where $\|\cdot\|$ denotes distance to the nearest integer. This is the exact expression for $F(t)$.

### The exponential sum input

Write $e(z)=\exp(2\pi i z)$. Take the exponent pair $(89/1282,997/1282)$ from [Tao–Trudgian–Yang, Theorem 20](https://arxiv.org/pdf/2501.16779#page=11). Their [Lemma 13(B)](https://arxiv.org/pdf/2501.16779#page=9) gives

$$
(\mu,\nu)=\left(\frac{997}{1282}-\frac12,\frac{89}{1282}+\frac12\right)
=\left(\frac{178}{641},\frac{365}{641}\right).
$$

We verify the hypotheses of [their Lemma 12](https://arxiv.org/pdf/2501.16779#page=9) and [condition (7)](https://arxiv.org/pdf/2501.16779#page=8). For an integer frequency $1\le j\le x^\gamma$ put $T=jU^{1/4}\sqrt M$. Then $jG(s)=T\Phi(s/M)$ with

$$
\Phi(z)=2\sqrt{z-\theta/M}\sqrt{1+\frac{M}{4\sqrt U}(z-\theta/M)} .
$$

On $[1,2]$, for every fixed $b\ge0$,

$$
\Phi^{(b+1)}(z)=\left(\frac{d}{dz}\right)^b z^{-1/2}
+O_b(M^{-1}+M/\sqrt U).
$$

Indeed the displayed function and all these derivatives depend smoothly on the two parameters $\theta/M$ and $M/(4\sqrt U)$ near $(0,0)$, where the function is $2\sqrt z$. The error tends uniformly to zero. This gives the required derivative bounds for $\sigma=1/2$ to any fixed finite order. Also $T/M\asymp j\sqrt x/D\gg1$ and tends to infinity. The lemma applies to every subinterval $I$ above. For any $\varepsilon>0$ it gives

$$
\left|\sum_{s\in I\cap\mathbb Z}e(jG(s))\right|
\ll_\varepsilon x^\varepsilon (j\sqrt x/D)^\mu R^\nu . \tag{14.2}
$$

Here the loss in the exponent pair estimate is absorbed into $x^\varepsilon$ since $T\asymp jD\ll x^{\gamma+d}$.

### Counting the sums

Set $H=\lfloor x^\gamma/100\rfloor$. If $\|G(s)\|\le 2x^{-\gamma}$, then each $e(jG(s))$ with $0\le j<H$ has real part at least $1/2$. Thus the required count on $I$ is at most

$$
\frac{4}{H^2}\sum_{s\in I\cap\mathbb Z}
\left|\sum_{0\le j<H}e(jG(s))\right|^2
\ll_\varepsilon W/H + x^\varepsilon(H\sqrt x/D)^\mu R^\nu .
$$

This follows by expanding the square, bounding the diagonal by $O(HW)$ before normalization and applying (14.2) at each nonzero frequency difference.

The power of $x$ in $(x^\gamma\sqrt x/D)^\mu R^\nu$ is

$$
\frac{178(\gamma+1/2-d)+365(2d-1/2)}{641}\le d-2\gamma .
$$

Equivalently $1460\gamma\le 187/2+89d$. At $d=1/2-\gamma$ this says $1549\gamma\le138$, with equality by construction. The right side increases with $d$. Consequently the cell costs $O_\varepsilon(Wx^{-\gamma+\varepsilon})$. Summing over $O(h/W)$ cells and $O(\log x)$ difference ranges proves (14.1), taking a smaller $\varepsilon$ first to absorb the logarithms in all ranges.

## 3. Consequences

For blocks of positive weight with $X\le x<2X$ from one chain, the closed intervals $[a,x]$ are disjoint. In the short range, positivity and (14.1) imply $\pi(x)-\pi(a)<k=o(h/\log x)$. The window packing in [Note 5, §4](05-short-blocks.md) and [Järviniemi, Theorem 3.2](https://arxiv.org/pdf/2212.10965#page=11) therefore give $\sum h\ll_\varepsilon X^{0.57+\varepsilon}$. Multiplying by the saving in (14.1) and summing dyadically, with the two epsilon losses chosen smaller than the prescribed one, proves the total weight estimate.

Under the layer restriction (D) of [Note 6](06-long-blocks.md), the bound in its first assertion improves to $f_T(N)-\pi(N)\ll_{\varepsilon,T} N^{\beta+\varepsilon}$. The same bound holds for unrestricted $f$ under (L) of that note, in particular under its three stated prime-pair hypotheses. These applications use the separate exclusion of sufficiently large positive blocks with $h\ge x^{0.525}$. The short-block argument alone leaves those blocks untreated and allows an individual short block to have positive weight.

The estimate for the union of possible short endpoints in [Note 8](08-deletions.md) still uses the sum of interval lengths. The extra factor $x^{-\gamma+\varepsilon}$ in (14.1) controls the number of terms in a chain inside a block.
