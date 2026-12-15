# 23. Averaging adjacent steps after Poisson summation

AI-assisted working proof, without a Lean certificate or peer review. [Note 21](21-shifts.md) gives a shorter argument with a slightly smaller saving. The argument below counts the same close steps as [Note 19](19-adjacent.md). In the longest sums it uses both integer parameters of the step and all the Fourier frequencies together. The external spacing input is [Robert and Sargos, Theorem 2, p. 12](https://perso.univ-st-etienne.fr/rool6510/robert-2006-crelle.pdf#page=12), applied only to ordinary square roots.

**Claim.** Let $c_1<\cdots<c_k=x$ be composites with strictly increasing totients, put $a=\varphi(c_1)$ and $h=x-a$, and suppose $h<x^{0.525}$. Then, for every $\varepsilon>0$,

$$
k\ll_\varepsilon h x^{-4/27+\varepsilon}. \tag{23.1}
$$

Consequently in any one strict chain up to $N_0$, the total positive weight from maximal composite blocks as in [Note 5, §1](05-short-blocks.md) with this restriction on $h$ is

$$
\ll_\varepsilon N_0^{1139/2700+\varepsilon},
\qquad \frac{1139}{2700}=\frac{57}{100}-\frac4{27}.
$$

The final step uses [Note 5, §4](05-short-blocks.md) and [Järviniemi, Theorem 3.2](https://arxiv.org/pdf/2212.10965#page=11). The claim gives no exclusion of individual positive blocks.

## 1. From adjacent terms to fractional parts

Use the parameters

$$
W=x^{4/27},\qquad \sqrt x=W^{27/8},\qquad
D=\sqrt x/W,\qquad L=\sqrt x/W^2=W^{11/8}.
$$

We may take $x$ arbitrarily large. We first recall the counting reduction, so the precise type of averaging needed later is explicit.

For every prime divisor $p$ of a selected term $n$,

$$
n/p\le n-\varphi(n)\le h.
$$

Thus $h\ge\sqrt x$, and $p>x^{0.475}/2$. All terms are products of two primes. Prime squares cost $O(1+h/\sqrt x)$ by their spacing. For nonsquares write $n=pq$ with $p>q$, and use coordinates $u=pq$, $v=(p-1)(q-1)$. Both increase inside $[x-h,x]$. Drop pairs with $p-q\le D$. Then the dropped $q$ lie between $\sqrt{x-h}-D$ and $\sqrt x$, and each has $O(1+h/\sqrt x)$ choices of $p$. Their number is $O(h/W)$ since $h/\sqrt x\le x^{0.025}\le D$.

For adjacent terms of the remaining subsequence, at most $2h/W$ steps have a change larger than $W$ in either coordinate. In any other step the factors move in opposite directions since they exceed $W$. Orient the step, possibly reversing the order, as

$$
(p,q)\longrightarrow (p+r,q-s),\qquad r,s\ge1.
$$

Write $\Delta u,\Delta v$ for the signed changes. They have the same sign and magnitude at most $W$. Hence

$$
m=r-s=\Delta u-\Delta v,\quad
m(q-s)=s(p-q+s)+\Delta u,\quad
1\le m\le W,\quad 1\le s\le 2W^2. \tag{23.2}
$$

Here $p-q>D>2W$ and $q\le\sqrt x$. Write $r=s+m$ throughout the counting reduction.

Group the base products $pq$ into $O(h/\sqrt x)$ intervals of width $\sqrt x$. Fix one with lower end $U\asymp x$. For given $m,s$ and two bases $(p,q),(p',q')$ we have

$$
|r(q-q')-s(p-p')|\le 2W,\qquad |pq-p'q'|\le\sqrt x.
$$

The first bound comes from $\Delta u=rq-sp-rs$. Multiplying the first difference by $q'$ and adding $s(pq-p'q')$ gives $(rq'+sp)(q-q')$. Thus $|q-q'|\le 2W/r+2$. Given $q$, the formula for $\Delta u$ gives at most $1+2W/s$ choices for $p$. A base and shift specify the entire step. Consequently for $s\le Y_0$ the count in this group is

$$
\ll \sum_{m\le W}\sum_{s\le Y_0}(1+W/(s+m))(1+W/s)
\ll W Y_0+W^2\log^2(2W) \tag{23.3}
$$

for $1\le Y_0\le 2W^2$, with positive integer indices. This follows by summing the harmonic series. In particular $s\le 8L$ costs $O(WL)$ and each $m,s$ with $s>L$ has bounded multiplicity.

For larger $s$, let $P=p+r/2$ and $Q=q-s/2$. Then

$$
rQ-sP=\Delta u,\qquad PQ=pq+\Delta u/2+rs/4.
$$

Since $r/s=1+O(W/s)$, $PQ\asymp x$ and $|rQ-sP|\le W$, both $P,Q$ are comparable to $\sqrt x$. Substituting $P=(rQ-\Delta u)/s$ shows that

$$
Q=\sqrt{\frac{s}{r}(U+rs/4)}+O(1).
$$

Indeed the two squares differ by $O(\sqrt x+QW/r)=O(\sqrt x)$. It follows from $P-Q=mQ/s-\Delta u/s$ and the integrality of $2(P-Q)$ that

$$
\|F_m(s)\|\ll W/s,\qquad
F_m(s)=2m\sqrt{\frac{U}{s(s+m)}+\frac14}. \tag{23.4}
$$

Here $\|\cdot\|$ denotes distance to the nearest integer. We will bound the count of all $(m,s)$ satisfying (23.4) in this group by $O_\varepsilon(W^{1+\varepsilon} L)$.

## 2. Fourier decomposition and the easier ranges

Take $S=2^{-i}W^2$ for integers $i\ge0$, keeping $S\ge4L$, so $[S,2S]$ covers all the remaining $s$ as $S$ varies. Put $H=\lfloor S/L\rfloor$. For a hit in (23.4), $H\|F_m(s)\|\ll W/L=o(1)$, so

$$
\frac{4}{H^2}\left|\sum_{0\le j<H} e(j F_m(s))\right|^2\ge1,\qquad e(z)=\exp(2\pi i z).
$$

Multiply by a fixed nonnegative smooth function $\omega(s/S)$ supported in $(1/2,3)$ and equal to one on $[1,2]$, and sum over all $s$ and $1\le m\le W$. The diagonal costs $O(WS/H)=O(WL)$. For nonzero frequency differences we may use the negative sign in the phase since the two signs are conjugate. Form dyadic ranges

$$
M/2<m\le M,\qquad J/2<j\le J,\quad j<H,
\qquad M=2^{-i_1}W,\quad J=2^{-i_2} S/L,
$$

with nonnegative integer $i_1,i_2$ and $M,J\ge1$. On each such pair of ranges it suffices to prove

$$
\frac1H\sum_{j,m}\left|\sum_{s\in\mathbb Z}\omega(s/S)e(-jF_m(s))\right|
\ll_\varepsilon W^{1+\varepsilon}L. \tag{23.5}
$$

Indeed the weights after expanding the square are bounded by $8/H$. Only $O(\log^3 W)$ boxes occur, a loss absorbed by reducing $\varepsilon$. The function in each sum is taken to be zero outside the support of the weight.

For the scales write

$$
S=W^{2-c},\quad M=W^{1-\beta_1},\quad J=(S/L)W^{-\beta_2},\quad
\lambda=\beta_1+\beta_2,\quad K=JM,\quad T=K\sqrt x/S=W^{3-\lambda}.
$$

All of $c,\beta_1,\beta_2$ are nonnegative. In particular $K/H\asymp W^{1-\lambda}$ and $T\ge W^{11/8}$. On the support, the second and third derivatives of $f(s)=-jF_m(s)$ have magnitudes comparable with $T/S^2,T/S^3$, respectively, and fixed signs. To see this write $A=2\sqrt U$ and $k'=jm$. Then

$$
f(s)=-\frac{Ak'}{\sqrt{s(s+m)}}\sqrt{1+\frac{s(s+m)}{A^2}} .
$$

After rescaling $s=Sz$ and dividing by $Ak'/S$, the phase tends to $-1/z$ in every fixed derivative on compact subsets of $(0,\infty)$, since $M/S$ and $S/A$ tend uniformly to zero.

We use the elementary second derivative bound $O(B\sqrt{\theta}+\theta^{-1/2})$ on an interval of length $O(B)$ when the second derivative has magnitude comparable with $\theta>0$. For completeness, the trivial bound suffices for $\theta\gg1$. Otherwise split the monotone derivative range at distance $\sqrt\theta$ from each integer. There are $O(1+B\theta)$ pieces. On pieces near integers the length in the original variable is $O(1/\sqrt\theta)$. On each other piece the exponential sum is $O(1/\sqrt\theta)$ by summation by parts with the factors $(e(f(n+1)-f(n))-1)^{-1}$, whose supremum and total variation there are $O(1/\sqrt\theta)$. Endpoint terms cost $O(1)$ per piece. Smooth weights of bounded variation follow by partial summation.

This gives a bound $\ll\sqrt T+S/\sqrt T$ for the inner sum in (23.5). The second term is at most $W^{21/16}<L$. The first, multiplied by $W^{-\lambda}$, is at most $L$ for $\lambda\ge1/12$.

Suppose next that $\lambda<1/12$ and $c\ge1/4$. For each unweighted partial interval of the support apply the differencing inequality with $Z=\lfloor S T^{-1/3}\rfloor\gg W^{3/8}$. For a sequence supported in an interval of $O(B)$ consecutive integers and $1\le Z\le B$ we use

$$
\left|\sum_n a_n\right|^2
\ll \frac{B}{Z}\left(\sum_n|a_n|^2+
2\operatorname{Re}\sum_{v=1}^{Z-1}(1-v/Z)\sum_n a_{n+v}\overline{a_n}\right). \tag{23.6}
$$

This is Cauchy–Schwarz applied after averaging $Z$ translates, with zero extension. At shift $v$ the differenced phase has second derivative of magnitude comparable with $vT/S^3$ by the third derivative bound. The square of the partial sum is therefore

$$
\ll S^2/Z + (S/Z)\sum_{1\le v<Z}
\left(\sqrt{vT/S}+\sqrt{S^3/(vT)}\right)
\ll S T^{1/3}+S^2 T^{-1/3}.
$$

Partial summation gives the bound $O(S^{1/2}T^{1/6}+S T^{-1/6})$ for the weighted sum. Both terms are $O(L)$ since $S\le W^{7/4}$ and $W^{35/12}\le T\le W^3$. This proves (23.5) outside the range

$$
0\le c<1/4,\qquad 0\le\lambda<1/12. \tag{23.7}
$$

## 3. The dual phase in the remaining range

In (23.7) put

$$
N=T/S=W^{1+c-\lambda},\qquad K=JM=W^{13/8-c-\lambda}.
$$

The letter $N$ in §§3–6 denotes a dual length. The dual frequency will be denoted by $n$ and is unrelated to the original composite terms.

We give details of the smooth Poisson transformation. One has

$$
\sum_s\omega(s/S)e(f(s))
=\frac{S}{\sqrt T}\sum_{n\asymp N}
B(j/J,m/M,n/N)e(g(n))+O(S/T), \tag{23.8}
$$

where $g(n)=f(s_n)-n s_n$, $f'(s_n)=n$. The weight $B$ is smooth with every fixed derivative bounded uniformly in the three displayed variables and supported in a fixed compact subinterval of $0<n/N<\infty$. Its dependence on the box parameters is suppressed. We need the phase only on this support and a slightly larger interval.

Here are details justifying the uniformity and the remainder. Poisson summation follows by expanding the smooth periodization in its absolutely convergent Fourier series. In the integral at frequency $n$ set $s=Sz$. The normalized phase $f(Sz)/T-(n/N)z$ has uniformly bounded derivatives of each positive order on a fixed enlargement of the support when $n\asymp N$, with second derivative negative and bounded away from zero. Its first derivative can vanish on the support only for $n/N$ in a fixed compact subinterval of $(0,\infty)$. Outside a slightly enlarged range two integrations by parts give $O(S(T+|n|S)^{-2})$ per frequency, totaling $O(S/T)$ or less. On the compact frequency range take a wider fixed interval for $z$, so that the stationary point lies in its interior for all the normalized parameters. This is possible by the smooth convergence to a positive multiple of $-1/z$ before subtracting $(n/N)z$. The multiple lies in a fixed compact subset of $(0,\infty)$.

Writing the normalized phase as $\psi$, use the change of variable $y=\operatorname{sgn}(z-z_0)\sqrt{2(\psi(z_0)-\psi(z))}$ at its maximum $z_0$. Taylor's integral remainder and the curvature bounds give a smooth change with derivative bounded above and away from zero and bounded derivatives of its inverse to every fixed order. The same bounds hold with parameter derivatives by implicit differentiation. For the resulting compactly supported amplitude $b$,

$$
\int b(y)e(-Ty^2/2)\,dy
=e(-1/8)T^{-1/2}b(0)+O(T^{-3/2}).
$$

Indeed Fourier inversion and the Gaussian integral give the left side as $e(-1/8)T^{-1/2}\int\widehat b(\xi)e(\xi^2/(2T))\,d\xi$, first inserting a Gaussian damping factor and then taking its limit. The error follows from the bounded second absolute moment of $\widehat b$ by repeated integration by parts. Thus the weight in (23.8) is $e(-1/8)\omega(z_0)/\sqrt{|\psi''(z_0)|}$. It vanishes near the compact frequency boundaries. The $O(N S T^{-3/2})$ total error here is $O(S/T)$ because $\sqrt T\le S$ in (23.7).

In what follows an error with smooth bounds means its derivatives of any fixed order in $j/J,m/M,n/N$ obey the same bound, with constants allowed to depend on the order. To expand $g$, write $w=s+m/2$. Uniformly for $w\asymp S$ one has

$$
f(w-m/2)=-\frac{Ak'}w-\frac{Ak'm^2}{8w^3}
+O\left(T\left((M/S)^4+(S/A)^2\right)\right).
$$

This follows by Taylor expansion in $(m/w)^2,(w/A)^2$ and holds with smooth bounds also in $w/S$. The stationary value of the leading phase $-Ak'/w-nw$ occurs at $w_0=\sqrt{Ak'/n}$. The change of the normalized stationary point $w/S$ on adding the perturbation is $O((M/S)^2+(S/A)^2)$ with smooth bounds. Evaluating the leading phase at the perturbed point costs only the square of this displacement times $O(T)$ since the first derivative vanishes at $w_0$. Evaluating the second term at $w_0$ incurs the same bound. These assertions with derivatives follow by Taylor expansion with parameters and the uniformly nonzero normalized curvature. We obtain

$$
g(n)=-2\sqrt{Ak'n}+\frac{mn}{2}
-\frac{m^2 n^{3/2}}{8\sqrt{Ak'}}+E(j,m,n),\qquad
E\ll T((M/S)^4+(S/A)^2)\ll 1+W^{1/4}. \tag{23.9}
$$

The error has smooth bounds. In particular $T(M/S)^4\le W^{-1+4c}\le1$, and $T(S/A)^2\ll W^{1/4}$. We will keep $E$ in the phase until differencing.

## 4. Correlations of dual sums

Let $Z=\lfloor W^{1/4-3\lambda}\rfloor$, so $1\le Z\ll N$. For each $j,m$ let $a_n=B(j/J,m/M,n/N)e(g(n))$ with zero extension, and denote its sum by $D_{j,m}$. We prove

$$
\frac1{K N^2}\sum_{j,m}|D_{j,m}|^2
\ll_\varepsilon W^{-1/4+3\lambda+\varepsilon}. \tag{23.10}
$$

Apply (23.6) with $B=N$ as the length parameter before summing over $j,m$. The diagonal contributes $O(1/Z)$. For the other terms split $1\le v<Z$ into dyadic ranges $V\le v<2V$, truncating the last. The weight $1-v/Z$ is retained. It suffices to bound each sum of correlations divided by $KNV$ by the right side of (23.10) in absolute value, since $\sum V\ll Z$.

For $v\asymp V$ the error difference $E(j,m,n+v)-E(j,m,n)$ is $O((1+W^{1/4})V/N)=O(1)$ with smooth bounds, by the mean value theorem. Indeed $N\ge W^{11/12}$ and $Z\le W^{1/4}$. We may absorb its exponential into the weight. Split into parity classes of $v,m$ to handle $e(mv/2)$. By (23.9) the remaining phase is

$$
-2\sqrt{A}\sqrt{jm}\,(\sqrt{n+v}-\sqrt n)
-\frac{1}{8\sqrt A}\frac{m^2}{\sqrt{jm}}
\big((n+v)^{3/2}-n^{3/2}\big). \tag{23.11}
$$

It suffices to work with products of bounded coefficients $\alpha_{n,v}\beta_{j,m}$. Indeed on a fixed rectangle in $j/J,m/M$ multiply the smooth weight by a cutoff equal to one on $[1/2,1]^2$ and expand periodically in those two variables. The Fourier coefficients depend on $n,v$ and are bounded by $O((1+|l_1|+|l_2|)^{-4})$ by integration by parts, uniformly in those indices. The sum of these bounds is finite. The sharp restrictions on $j,m$ and $n,v$ belong to their respective coefficient factors. Thus this reduction preserves the required bound.

## 5. Two spacing estimates

The two terms in (23.11) can be written as $X a_1 b_1+Y a_2 b_2$ with bounded real coordinates depending on $(n,v)$ and $(j,m)$ respectively, where

$$
X=SV,\qquad Y=\max(1,VM^2/S).
$$

Indeed their sizes are $O(\sqrt{AK} V/\sqrt N)$ and $O(M^2 V\sqrt N/\sqrt{AK})$, respectively, and $\sqrt{AK/N}\asymp S$. For the first coordinate take

$$
a_1=\frac{\sqrt N}{V}(\sqrt{n+v}-\sqrt n),\qquad b_1=c_*\sqrt{jm/K},
$$

where $c_*$ has absolute value bounded above and bounded away from zero. The other coordinates are obtained by normalizing the remaining factors, absorbing any coefficient of size $O(1)$.

**Spacing for $(n,v)$.** The number of ordered pairs of these indices for which $|a_1-a'_1|\ll 1/X$ is $O(NV)$. To see this, expand symmetrically to obtain

$$
\sqrt{n+v}-\sqrt n=\frac{v}{2\sqrt{n+v/2}}\big(1+O(V^2/N^2)\big).
$$

The normalized values are bounded above and away from zero. Squaring and clearing denominators gives

$$
|v^2(2n'+v')-(v')^2(2n+v)|\ll V^2N/X+V^4/N\ll1.
$$

Here $VN/S\le W^{-3/4+2c-4\lambda}$ and $V^4/N\le W^{-c-11\lambda}$. For fixed $v,v'$ the integer on the left before absolute values has only boundedly many choices. For each choice the linear equation in $n,n'$ has $O(1+N\gcd(v,v')^2/V^2)$ solutions by the spacing of solutions. Sum using $\sum_{v,v'\asymp V}\gcd(v,v')^2\ll V^3$, obtained by summing $d^2$ over common divisors. This gives $O(V^2+NV)=O(NV)$.

**Spacing for differences on the other side.** For four $(j_i,m_i)$ write $k_i=j_i m_i$. The number with

$$
|\sqrt{k_1}-\sqrt{k_2}-\sqrt{k_3}+\sqrt{k_4}|\ll\sqrt K/X
$$

is $O_\varepsilon(W^\varepsilon(K^2+K^4/X))$. This is [Robert and Sargos, Theorem 2](https://perso.univ-st-etienne.fr/rool6510/robert-2006-crelle.pdf#page=12) with exponent $1/2$, times the divisor bound for the multiplicity of each $k_i$. To pass from a single dyadic interval of integers to $K/4\le k_i\le K$, one may enlarge to a union of boundedly many such intervals. Partition the real line into bins of length $\sqrt K/X$. For any four dyadic parts the count of close pairs of sums of two roots is bounded, by Cauchy–Schwarz on bins and their boundedly many neighbors, by the geometric mean of two counts of equal-bin pairs of sums. Each such count concerns sums from two parts $A,B$ on both sides. Rearrange to compare differences from $A$ with differences from $B$, and use the same bin Cauchy–Schwarz once more. This reduces to the single-part estimates with a constant change of tolerance. Since

$$
X/K^2\le W^{-1+c-\lambda}\le1,
$$

the bound is $O_\varepsilon(W^\varepsilon K^4/X)$. This also bounds the number of pairs of differences of the normalized $b_1$ within $O(1/X)$.

## 6. Double large sieve and conclusion

We include the two-dimensional inequality being used. Suppose $a,b$ range over two finite indexed families in a fixed bounded rectangle, with coefficients of magnitude at most one. For $X,Y\ge1$ write $B_a$ for the number of ordered pairs with coordinate differences at most $1/X,1/Y$, respectively, and similarly $B_b$. Then

$$
\left|\sum_{a,b} \alpha_a\beta_b\,e(X a_1 b_1+Y a_2 b_2)\right|^2
\ll XY B_a B_b. \tag{23.12}
$$

For a proof let $P,Q$ be integers comparable with $X,Y$, respectively, chosen sufficiently large multiples that the indices $\lfloor X a_1\rfloor,\lfloor Y a_2\rfloor$ lie in intervals of fewer than $P,Q$ consecutive integers. Split $a$ at these integer indices and split $b$ at $\lfloor P b_1\rfloor,\lfloor Q b_2\rfloor$. The principal phase is the dot product of the two integer index pairs with denominators $P,Q$. In each coordinate, writing $Xa_1=i+\xi$, $Pb_1=l+\zeta$, the remaining terms are $(i/P)\zeta+\xi(l/P)+\xi\zeta/P$, and likewise for the other coordinate. The exponential of these terms has an absolutely convergent power series in products of bounded functions of $a$ and $b$, with total coefficient cost $O(1)$ after normalizing each factor. For the principal phase, group the coefficients by indices modulo $P,Q$. Their squared norms are $O(B_a)$ and $O(B_b)$ since each residue class comes from boundedly many boxes and points within one box are close. Orthogonality of the finite Fourier transform and Cauchy–Schwarz give (23.12).

Apply Cauchy–Schwarz first on the $(n,v)$ side of the normalized correlation in §4. On squaring, it is bounded by

$$
\frac{O(1)}{NV K^2}
\sum_{n,v}\left|\sum_{j,m}\beta_{j,m}
e(X a_1 b_1+Y a_2 b_2)\right|^2.
$$

Expand the square and use (23.12) on the $(n,v)$ points and the indexed family of differences of the $(j,m)$ points. The two spacing bounds in §5 apply after dropping the second-coordinate restrictions. Hence the normalized correlation itself has absolute value at most

$$
\ll_\varepsilon W^\varepsilon
\left(\frac{XY\cdot NV\cdot K^4/X}{(NV K^2)^2}\right)^{1/4}
=W^\varepsilon\left(\frac{Y}{NV}\right)^{1/4}.
$$

Here $1/(NV)\le W^{-1+\lambda}$ and $M^2/(SN)=M^2/T\le W^{-1+\lambda}$. This proves the required bound $O_\varepsilon(W^{-1/4+3\lambda+\varepsilon})$ and (23.10).

Finally apply Cauchy–Schwarz to (23.8) over $j,m$, using (23.10). The left side of (23.5) is

$$
\ll_\varepsilon \frac{K}{H}
\left(\frac{SN}{\sqrt T}W^{-1/8+3\lambda/2+\varepsilon}+\frac S T\right)
\ll_\varepsilon W^{1+\varepsilon}L,
$$

because $SN=T$ and $W^{-\lambda}\sqrt T\,W^{-1/8+3\lambda/2}=W^{11/8}$. The error term fits since $S/T=1/N$. This proves (23.5) in the remaining boxes. By §§1–2 the cost in one product interval is $O_\varepsilon(W^{1+\varepsilon}L)$. Multiplying by $O(h/\sqrt x)$ and using $W^2L=\sqrt x$ proves (23.1) with the stated convention on epsilon losses.

For a positive block $\pi(x)-\pi(a)<k=o(h/\log x)$. In one strict chain all block intervals $[a,x]$ are disjoint. The window packing in Note 5 therefore gives $\sum h\ll_\varepsilon X_0^{0.57+\varepsilon}$ for positive short blocks ending in $[X_0,2X_0)$. Bound each weight by (23.1), sum dyadically, and choose the two auxiliary losses smaller than the prescribed $\varepsilon$. This yields the asserted total bound.
