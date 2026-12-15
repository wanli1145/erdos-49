# 22. A lower bound on the width of an obstruction and an enlarged finite family

These are AI-assisted written arguments about **strictly increasing** totients. They use the finite inputs of [Note 17](17-interval.md) and [Note 18](18-computation.md). In particular, we rely on the prime-window counts and published gap records used in Note 17. The unrestricted scan in Note 18 ends at $10^{10}$. The larger cutoff for equality below applies to a restricted set.

## 1. Width of a block with nonnegative weight

Let $c_1<\cdots<c_k=x$ be composites with strictly increasing totients. Write

$$
a=\varphi(c_1),\qquad h=x-a,\qquad y=\sqrt x,\qquad z=(y-1)^2,\qquad T=z-a.
$$

**Proposition.** If $10^{10}<x\le 4\cdot10^{18}$ and $k\ge\pi(x)-\pi(a)$, then

$$
h\ge 2\sqrt x-1+
\max\{18156,\ 0.008\sqrt x,\ 1.4\cdot10^{-6}x^{3/4}\}.
$$

This applies even to a block of weight zero and does not assume minimality. The finite range matters for each of the three constants.

Since $h=2y-1+T$ and $10^5<y\le 2\cdot10^9$, the claim holds immediately if $T>y/2$. Assume henceforth $T\le y/2$. Then $h<2.5y$ and $a>(y-2)^2$. Every term $n$ has $n>a$ and $n-\varphi(n)\le h$. Three or more prime factors, counted with multiplicity, would give

$$
n-\varphi(n)\ge n^{2/3}>(x/2)^{2/3}>2.5y
$$

by using the least prime factor. Thus all terms are semiprimes. There is at most one square, since its prime root would have to be odd and in $(y-2,y]$. If there were no nonsquare, then $x$ would be a prime square with $k=1$ and $a=x-y$. This contradicts the second bound in (17.3), which gives at least 1000 primes even in $(x-y+1,x]$.

Write $K$ for the number of nonsquares. They have the form $n=pq$ with primes $p>q$, where

$$
q\ge n/h>(x-2.5y)/(2.5y)>y/3.
$$

For each,

$$
a\le\varphi(n)=n-p-q+1\le(\sqrt n-1)^2\le z.
$$

In particular $T\ge0$. The span of these totients is at most $T$, and the span of the nonsquares themselves is at most

$$
x-(\sqrt a+1)^2=T+\frac{2T}{y-1+\sqrt a}\le T+1.
$$

Each such totient is divisible by $4$ and is $0$ or $1$ modulo $3$, since both primes exceed $3$. The distinct values are therefore $0$ or $4$ modulo $12$, giving $K\le T/6+2$. On the other hand, (17.3) and the weight hypothesis give

$$
K\ge\pi(x)-\pi(z)-1\ge3028.
$$

For $x\ge7\cdot10^{11}$ we also have

$$
K\ge(2y-1)/1476-2. \tag{22.1}
$$

Indeed, from $x$ one reaches the preceding prime in distance strictly less than 1476 and each further prime in distance at most 1476, by Note 17, §2. Thus $(z,x]$ contains at least $\lfloor(2y-1)/1476\rfloor$ primes.

It follows that $T\ge6K-12\ge18156$. This covers $0.008y$ when $x<7\cdot10^{11}$. Above that threshold, (22.1) gives $T\ge y/123-25>0.008y$. These estimates cover the third claimed bound too when $y<25\cdot10^6$, since $1.4\cdot10^{-6}\sqrt y\le0.007$ there.

## 2. Counting changes of the two factors

Suppose now $25\cdot10^6\le y\le 2\cdot10^9$. We refine the adjacent-step argument of [Note 19](19-adjacent.md) with explicit constants. Put

$$
D=\left\lfloor\frac{\sqrt y}{450}\right\rfloor,\qquad
R=0.6D\sqrt y,\qquad M_0=\frac{Dy}{2R}+1.
$$

Across the $K$ nonsquares, the $p$ coordinates are distinct, as are the $q$ coordinates. Moreover, in order of increasing $p$ the $q$ coordinates decrease strictly. In fact, if both prime coordinates were nondecreasing with at least one changing, the product would change by at least $2y/3$ since the primes are odd and exceed $y/3$. This exceeds $T+1$. This observation concerns the order by **factor size**. The chain itself stays in order of increasing product.

Remove for this count all nonsquares with $(p-q)/2\le R$. Then $q\ge\sqrt n-R>y-1-R$ and $q\le y$, since $\sqrt n\ge\sqrt a+1>y-1$. There are at most

$$
\frac{48}{210}(R+2)+48
$$

such terms, by distinctness of $q$ and the 48 invertible residue classes modulo 210.

Take adjacent terms in the remaining subsequence in chain order. Orient each pair, reversing it if necessary, to write it as $(p,q)$ followed by $(p+i,q-j)$ with $i,j$ positive even integers. Write $d,e$ for the signed changes in product and totient, and put

$$
t=(i-j)/2,\qquad c=(|d|+|e|)/2.
$$

The changes have the same sign. Thus

$$
d=2tq-j(p-q+i),\qquad e=d-2t,\qquad c=|d-t|.
$$

The sum of the $c$ over all adjacent pairs is at most $T+1$, by telescoping the absolute changes in the original chain order. Each pair can be charged $c/D$ plus a remainder $(1-c/D)_+$, where $v_+=\max(v,0)$.

Consider pairs with $c<D$. Since $|d|\le2c<2D$, $p-q>2R$ and $R>D$, the formula for $d$ excludes $t\le0$. Also $|t|\le c$. Writing $j=2v$ we obtain

$$
1\le t<D,\qquad
1\le v\le\frac{ty}{2R}+\frac{D}{2R}\le M_0.
$$

For fixed $t,v$ the values of $i,j$ are fixed. Distinct such pairs have distinct bases $(p,q)$, since the shifts determine the other endpoint. The values $d=iq-jp-ij$ are spaced by at least $2(i+j)=4(2v+t)$, by the opposite order of the two odd prime coordinates. As $|d-t|<D$, there are at most $1+D/(4v)$ possibilities. Each remainder is at most $1-t/D$.

Summing first over $v$ and then $t$ gives

$$
\begin{aligned}
\sum(1-c/D)_+
&\le\sum_{t=1}^{D-1}(1-t/D)
\left(\frac{ty}{2R}+\frac{D}{2R}+\frac D4(1+\log M_0)\right)\\
&\le\frac{D^2 y}{12R}+\frac D4+\frac{D^2}{4}(1+\log M_0).
\end{aligned}
$$

Here $\sum_{t=1}^{D-1}t(1-t/D)=(D^2-1)/6$, $\sum_{t=1}^{D-1}(1-t/D)<D/2$ and $R\ge D$. Adding one for the first remaining term and restoring the removed terms yields

$$
K\le 50+\frac{T+1}{D}+\frac{48}{210}R+
\frac{D^2y}{12R}+\frac D4+\frac{D^2}{4}(1+\log M_0).
$$

We have $D\ge0.002\sqrt y$ by $\sqrt y\ge5000$, and $M_0<38000$ gives $1+\log M_0<12$. The two terms involving $R$ sum to less than $0.277D\sqrt y$. Apart from $(T+1)/D$ the upper bound is therefore at most

$$
y\left(\frac{50}{25\cdot10^6}+\frac{0.277}{450}
+\frac1{1800\cdot5000}+\frac{3}{450^2}\right)<0.00064y.
$$

By (22.1), $K\ge0.00135y$. Consequently $T+1\ge0.00071yD\ge1.42\cdot10^{-6}y^{3/2}$. This implies the stated bound on $T$ and proves the proposition.

## 3. A finite family including products of nearby primes

The following is a separate application of the prime counts. Let $\mathcal T$ be the enlarged family of Note 18, §2, with $B=2^{32}$ and $M=10^{10}$. It contains all primes. We may include every integer through $B$, the layers of [Note 7](07-effective.md) with $2^j\le V(n)$, and the sparse remainder of that note, with the same conditions imposed from this value of $B$.

**Theorem.** To $\mathcal T$ one may simultaneously add

1. all perfect powers and all composite neighbors $m^2\pm1$ of squares,
2. all products $pq>M$ of primes with $q<p\le1.004q$,
3. any 700 additional composite integers.

On the resulting set the longest strict chain has size $\pi(N)$ for every $2\le N\le4\cdot10^{18}$. The number 700 is a total allowance. No assertion of sharpness is made.

Suppose otherwise. By the disjoint-block accounting of [Note 5](05-short-blocks.md) choose a positive block minimal under term deletion. Its endpoint satisfies $M<x\le4\cdot10^{18}$ by the unrestricted prefix check. Retain $a,x,y,h$ from Section 1 and put $u=\log x$. Then $23<u<43$.

### Counting the additions through the endpoint

By Note 18, §3 the additions in items 1 and 3 number at most $3y+x/(100u^3)$ through $x$, since that estimate allows 3000 additional terms. Write $P(x)$ for the number in item 2. Here $99800<q\le y$ because $1.004\cdot99800^2<M$. For each $q$ the count of possible primes $p$ is at most

$$
\frac{48}{210}\cdot0.004q+48\le0.0014q
$$

by the same residue count as before. By the explicit prime-counting bounds of [Dusart, Theorem 6.9](https://arxiv.org/pdf/1002.0442#page=9), $\pi(99800)>9400$ and $\pi(y)\le y/(\log y-1.1)$ for $y\ge10^5$. For the first inequality use $\log(99800)<11.52$ and the lower bound $99800/(\log(99800)-1)$. Thus

$$
P(x)\le0.0014y(\pi(y)-\pi(99800))
\le\frac{0.0028x}{u-2.2}-13.16y. \tag{22.2}
$$

Including the sparse remainder of $\mathcal T$, the total budget beyond the layers and the initial segment is at most

$$
Q(x)=3y+0.51x/u^3+P(x).
$$

### Excluding long blocks

Since $23<u<43$, we have $\log u<4$ and $16\le V(x)=u/(2\log 2)<32$. Only four layers are possible. For $S_4(x)=\sum_{j=1}^4\pi(x/2^j)$ we claim

$$
\pi(x)-S_4(x)>959035+Q(x). \tag{22.3}
$$

Use the bounds from Notes 7 and 18,

$$
\pi(x)\ge x/(u-1)+0.93x/u^3,\qquad
\frac{S_4(x)}{x/(u-1)}
\le\sum_{j=1}^4\frac{2^{-j}(u-1)}{u-1.1-0.69315j}.
$$

The sum decreases with $u$ and is less than $0.9975$ at $u=23$. For $23<u<24$ we have

$$
\frac{0.0028(u-1)}{u-2.2}-0.0025
\le\frac{0.0028\cdot22}{20.8}-0.0025<0.000462.
$$

The resulting cost $0.000462x/(u-1)$ is less than $3.43y$ since $y<e^{12}<163000$. In contrast

$$
13.16y-3y-959035+0.42x/u^3
\ge(13.16-3-9.591+0.42\cdot10^5/24^3)y>3.60y.
$$

Together with (22.2) this gives (22.3). For $24\le u<43$ the four summands evaluated at $24$ are bounded above by $0.5179,0.2673,0.1381,0.0715$, whose sum is below $0.995$. Also

$$
0.0028\frac{u-1}{u-2.2}+\frac{959035(u-1)}{x}
\le0.0028\frac{23}{21.8}+\frac{959035\cdot23}{2.6\cdot10^{10}}<0.005
$$

by $e^{24}>2.6\cdot10^{10}$ and monotonicity. The remaining $0.42x/u^3$ exceeds $3y$ since $e^{u/2}/u^3$ increases for $u>6$ and $0.42\cdot10^5/24^3>3$. This proves (22.3) in full.

Suppose $h\ge x/u$. If $a\le B$, prepend the primes through $a$ to the block. By the finite scan its portion through $B$ costs at most $\pi(B)$. Note 18 gives $\pi(B)-S_4(B)=959035$, so

$$
\pi(a)+k\le\pi(B)+S_4(x)-S_4(B)+Q(x)<\pi(x).
$$

If $B<a\le x/2$, each selected layer term is even and at least $2a$. Since $S_4(2a-1)\ge\pi(a)$, as in [Note 10](10-obstructions.md), we have $\pi(a)+k\le S_4(x)+Q(x)<\pi(x)$.

Finally, for $x/2<a\le x(1-1/u)$ there are no layer terms or initial-segment terms. The explicit comparison of Note 7, §3 gives

$$
\pi(x)-\pi(a)>(0.83u-1)x/u^3>Q(x).
$$

Indeed $0.83u-1>18$, whereas

$$
\frac{u^3}{x}Q(x)
\le 0.42+0.51+0.0028\cdot43^2\frac{23}{20.8}<7
$$

by (22.2) and $3u^3/y<0.42$. All three cases contradict positive weight.

### Excluding short blocks

If $h<x/u$, all terms exceed $B$ and have totient at least $a>x(1-1/u)$. This excludes the layers and the sparse remainder, since $n(1-1/\log n)$ is increasing in this range. Hence all terms must be additions.

Note 17 gives at least $3030$ selected terms in $(z,x]$. More precisely, (17.2) there requires at least $\pi(x)-\pi(z)+1$ terms. In that interval the perfect powers and square neighbors together cost at most $21$ terms by Note 18, §3. For a product in item 2 we have

$$
\frac{y-1}{\sqrt{1.004}}<q\le y.
$$

The interval for $q$ has length below $0.002y+1$ since $1/\sqrt{1.004}>0.998$. For each $q$ there are at most two choices of $p$, as three odd primes would span at least four and $4q>2y-1=x-z$. Using residues modulo 210 again, the total number of additions in $(z,x]$ is at most

$$
21+700+\frac{96}{210}(0.002y+1)+96
<818+0.000915y.
$$

For $y\le2.24\cdot10^6$ this is less than 3030. For larger $y$ it is less than $(2y-1)/1476$, since $1/738-0.000915>0.00044$ and $0.00044\cdot2.24\cdot10^6>819$. The gap estimate used in (22.1) gives $\pi(x)-\pi(z)+1\ge(2y-1)/1476$ in this range. Again there is a contradiction. This proves the theorem.
