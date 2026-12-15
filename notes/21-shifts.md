# 21. Counting possible shifts with an exponent pair

This is an AI-assisted working proof. It has no Lean certificate. It gives a short proof of a saving beyond the elementary exponent $1/8$ in [Note 19](19-adjacent.md).

**Proposition.** For a strictly increasing sequence of composites $c_1<\cdots<c_k=x$ with strictly increasing totients, write $a=\varphi(c_1)$, $h=x-a$. If $h<x^{0.525}$ then, for every $\varepsilon>0$,

$$
k\ll_\varepsilon h x^{-\gamma+\varepsilon},
\qquad \gamma=\frac{641}{4380}.
$$

## 1. A necessary condition on a shift

For large $x$ put

$$
W=x^\gamma,\qquad D=\sqrt x/W,\qquad L=\sqrt x/W^2=W^{908/641}.
$$

Apply [Note 19, §§1–2](19-adjacent.md) with this $W$. Squares, terms $pq$ with $p-q\le D$ and steps with a large change cost $O(h/W)$ in total. Orient each remaining step as $(p,q)\to(p+r,q-s)$ and set $m=r-s$. We have $1\le m\le W$, $s\ge1$, and
$$
m(q-s)=s(p-q+s)+\Delta u,\qquad |\Delta u|\le W,
$$
where $\Delta u$ is the signed product difference. Hence $s\le(m\sqrt x+W)/D\le 2mW$.

Group the base products $pq$ in intervals of width $\sqrt x$. Fix one interval with lower end $U\asymp x$. By (19.3) the cost of $s\le 8L$ in this interval is $O(WL)$, and each remaining $m,s$ contributes $O(1)$ steps. We need a saving on the number of possible shifts.

Set $P=p+r/2$ and $Q=q-s/2$. Direct multiplication gives
$$
rQ-sP=\Delta u,\qquad PQ=pq+\Delta u/2+rs/4.
$$
Since $r/s=1+O(W/s)$ and $rs\ll W^4=o(x)$, both midpoints are comparable with $\sqrt x$. Substituting $P=(rQ-\Delta u)/s$ shows that
$$
Q^2=\frac{s}{r}(U+rs/4)+O(\sqrt x+WQ/r).
$$
Taking square roots costs $O(1)$ in $Q$. Since $2(P-Q)=2mQ/s-2\Delta u/s$ is integral, a necessary condition is
$$
\|F_m(s)\|\ll W/s,\qquad F_m(s)=2m\sqrt{\frac{U}{s(s+m)}+\frac14}, \tag{21.1}
$$
where $\|\cdot\|$ denotes distance to the nearest integer.

## 2. One exponential sum at a time

Fix $m$ and take dyadic intervals $[S,2S]$ covering the remaining range, with $4L\le S\le 2mW$. Put $H=\lfloor S/L\rfloor$. On a hit in (21.1) we have $H\|F_m(s)\|\ll W/L=o(1)$. Thus its indicator is bounded above by

$$
\frac4{H^2}\left|\sum_{0\le j<H}e(jF_m(s))\right|^2,\qquad e(z)=\exp(2\pi i z).
$$

Expand and sum over $s$. The diagonal costs $O(S/H)=O(L)$, and the total absolute weight on all other frequencies is at most four. For $1\le j<H$ write
$$
-jF_m(s)=T\Phi(s/S),\quad T=\frac{2jm\sqrt U}{S},\quad
\Phi(z)=-\sqrt{\frac{1}{z(z+m/S)}+\frac{S^2}{4U}}.
$$

We have $T\ge S$ for large $x$ since $S^2/(m\sqrt x)\ll W^3/\sqrt x=o(1)$. Also $T\ll W\sqrt x/L=W^3$. Uniformly on $[1,2]$, $\Phi$ tends to $-1/z$ with every fixed number of derivatives, as $m/S$ and $S^2/U$ tend uniformly to zero. In particular its first derivative approaches $z^{-2}$, giving the hypothesis with $\sigma=2$ of [Tao, Trudgian and Yang, (7) and Lemma 12](https://arxiv.org/pdf/2501.16779#page=9).

Apply the B-process of their Lemma 13 to the first pair in [their Theorem 20](https://arxiv.org/pdf/2501.16779#page=11). This sends $(89/1282,997/1282)$ to $(\mu,\nu)=(178/641,365/641)$. Therefore, for either sign,
$$
\left|\sum_{S\le s\le 2S}e(\pm jF_m(s))\right|
\ll_\varepsilon x^\varepsilon (T/S)^\mu S^\nu
\ll_\varepsilon x^\varepsilon W^{\mu+2\nu}
=x^\varepsilon L.
$$

Here $\nu>\mu$ and $S\le2W^2$. Summing over $m$ and absorbing the logarithmic number of scales into $x^\varepsilon$ gives $O_\varepsilon(WLx^\varepsilon)$ per interval of base products. There are $O(h/\sqrt x)$ intervals because $h\ge\sqrt x$. Since $WL=\sqrt x/W$, this proves the proposition.

## 3. Positive weight

In any strict chain through $N$, take the maximal composite blocks defined in [Note 5, §1](05-short-blocks.md). Sum $k-\pi(x)+\pi(a)$ over just those of positive weight and $h<x^{0.525}$. The argument of Note 5, §4 using [Järviniemi, Theorem 3.2](https://arxiv.org/pdf/2212.10965#page=11) gives a bound for this sum of
$$
O_\varepsilon(N^{4639/10950+\varepsilon}),\qquad
\frac{4639}{10950}=\frac{57}{100}-\frac{641}{4380}.
$$
Indeed the positive blocks have disjoint intervals and $o(h/\log x)$ primes, so their total length in $X\le x<2X$ is $O_\varepsilon(X^{0.57+\varepsilon})$. Apply the proposition and sum the dyadic estimates. This bound permits individual exceptions and gives no control of long blocks.
