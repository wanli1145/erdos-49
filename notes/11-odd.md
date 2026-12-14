# 11. Odd integers with totient ratio close to one half

Write $\rho(n)=\varphi(n)/n=\prod_{p\mid n}(1-1/p)$, with products over primes. We prove two estimates for all odd integers, without any chain assumption.

**Global bound.** Uniformly for $2\le T\le X$,

$$
\#\{n\le X:n\text{ odd},\ |2\rho(n)-1|\le 1/T\}\ll X/\sqrt T.
$$

**Local bound.** Fix $\sigma,\delta,A>0$. In every interval $I\subseteq[1,X]$ of length $H\ge X^\sigma$,

$$
\#\{n\in I:n\text{ odd},\ |2\rho(n)-1|\le X^{-\delta}\}
\ll_{\sigma,\delta,A} H/(\log X)^A.
$$

## 1. Prime factors in dyadic intervals

Let $K(n)$ be the largest number of distinct prime factors of $n$ in a single interval $I_j=[2^j,2^{j+1})$, $j\ge1$, and put $K(1)=0$. For $m\ge2$ and all $Z>0$ we have, with an absolute constant $C$,

$$
\#\{n\le Z:K(n)\ge m\}\ll Z C^m/m!. \tag{11.1}
$$

Indeed $\sum_{p\in I_j}1/p\le C/j$. For $j\ge2$ the product of these primes divides $\binom{2^{j+1}}{2^j}\le 2^{2^{j+1}}$, and $j=1$ is immediate. Count multiples of products of $m$ distinct primes in $I_j$. Their total count with multiplicity is at most $Z(C/j)^m/m!$. Sum over $j$ using $\sum_{j\ge1}j^{-m}\le 2$.

For $K\ge1$ let $\mathcal W_K$ consist of all positive integers supported on the first $K$ primes of each $I_j$, taking all primes there if fewer occur. Then

$$
\sum_{v\in\mathcal W_K}1/v\ll K. \tag{11.2}
$$

In the Euler product the factors for primes up to $2K$ cost at most $\prod_{i=2}^{2K}(1-1/i)^{-1}=2K$. The remaining primes have reciprocal sum at most $\sum_{2^j>K}K/2^j\le2$, and $-\log(1-1/p)\le2/p$.

For fixed squarefree $r$ with $K(r)=K$, every integer $w$ supported on the primes of $r$ maps injectively to some $v\in\mathcal W_K$ with $v\le w$. In each $I_j$ replace the primes of $r$ in increasing order by the first primes there, keeping each exponent, including zeros. This injection is used only with $r$ fixed.

## 2. Proof of the global bound

Take $T>4$, since smaller $T$ is immediate. Set $R=\sqrt T/2$. For an odd integer $n$ counted above put $r=\operatorname{rad}(n)$, the product of its distinct prime factors, and $K=K(r)$. For every odd $P$,

$$
|2\rho(P)-1|=|2\varphi(P)-P|/P\ge 1/P.
$$

Since $\rho(r)=\rho(n)$ we have $r\ge T$ and $K\ge1$. The terms with $K^4>R$ cost $O(X/R)$ by (11.1), since

$$
X\sum_{K^4>R} C^K/K!\le (X/R)\sum_{K\ge2}K^4 C^K/K!.
$$

Fix $K$ with $K^4\le R$ and set $D=RK^4\le T/4$. We will find a divisor $d\mid r$ with

$$
RK^3/11\le d\le D. \tag{11.3}
$$

Multiply the primes of $r$ in increasing order, beginning with $P=1$. While the current product $P<D$, let $p$ be the next prime. If $p\in I_j$ then

$$
0\le\rho(P)-\rho(n)\le\sum_{q\mid r/P,\ q\ \mathrm{prime}}1/q
\le\sum_{i\ge j} K/2^i\le 4K/p.
$$

Thus $1/P\le 1/T+8K/p$, giving $p\le11KP$. At each step the intervals $[d,11Kd]$ for $d\mid P$ cover $[1,11KP]$. This holds initially, and adjoining $p$ adds the old cover multiplied by $p$, which overlaps it. Stop at the first product reaching $D$ and take a covering interval containing $D$. This proves (11.3).

Write $r=du$, $n=rw$. Since $r$ is squarefree, $\rho(n)=\rho(d)\rho(u)$. For fixed $u$ we have $\rho(u)\ge\rho(n)\ge1/4$, so the condition $|2\rho(u)\rho(d)-1|\le1/T$ confines $\rho(d)$ to an interval of length at most $4/T=R^{-2}$. Distinct squarefree $d$ give different ratios. Indeed after cancelling common factors in the products for two equal ratios, the largest remaining prime divides only one side after cross multiplication. The spacing is at least $D^{-2}$, giving at most $1+K^8$ choices of $d$.

Write $\omega(d)$ for the number of distinct prime factors. Among $d$ with $\omega(d)\ge K/2$, the spacing is at least $2^{\lceil K/2\rceil}/D^2$, since each $\varphi(d)$ is divisible by $2^{\lceil K/2\rceil}$. This gives $O(1+K^8 2^{-K/2})=O(1)$ choices. In the other case $K(u)>K/2$, by looking at a dyadic interval containing $K$ prime factors of $r$.

For each fixed $u,d$ use the injection of Section 1 on $w$. By (11.3) the resulting $v$ satisfies

$$
uv\le Y=11X/(RK^3).
$$

The case $\omega(d)\ge K/2$ therefore contributes $O(\sum_{v\in\mathcal W_K}Y/v)=O(YK)$ by (11.2). For $\omega(d)<K/2$ and $K\ge3$, apply (11.1) to $u\le Y/v$ with $m=\lceil K/2\rceil$. The count is

$$
\ll (1+K^8)\frac{C^m}{m!}\sum_{v\in\mathcal W_K}Y/v\ll YK.
$$

For $K=1,2$ the crude $1+K^8$ bound already suffices. Finally $\sum_{K\ge1}11X/(RK^2)\ll X/R$, proving the global estimate.

## 3. Proof of the local bound

Take $X$ sufficiently large and set $B=2A+6$, $Y=(\log X)^B$. For each odd $n$ under consideration put $u=\prod_{p\mid n,\ p\le Y}p$. Since $n$ has at most $\log X/\log 2$ distinct prime factors,

$$
|2\rho(u)-1|\le X^{-\delta}+2\sum_{p\mid n,\ p>Y}1/p
\le 5\log X/Y=1/T_0.
$$

First consider $u\le H$. Each such $u$ divides at most $2H/u$ integers in $I$. The global bound gives

$$
\sum_{\substack{u\le H,\ u\ \mathrm{odd}\\ |2\rho(u)-1|\le 1/T_0}}\frac1u
\ll \frac{\log X}{\sqrt{T_0}}.
$$

Indeed no $u<T_0$ qualifies by oddness, and each dyadic range above it contributes $O(1/\sqrt{T_0})$. The count is $O(H(\log X)^{(3-B)/2})$.

If $u>H$, multiply its primes until first reaching $H/Y$. The resulting divisor $d$ lies in $[H/Y,H]$ and has only prime factors at most $Y$. With $\beta=1/\log Y$, counting multiples of these divisors costs at most

$$
2H(H/Y)^{-\beta}\prod_{p\le Y}(1-p^{-1+\beta})^{-1}
\ll H\exp\left(-\frac{\sigma\log X}{2\log Y}\right)(\log Y)^{O(1)}.
$$

Here $H/Y\ge X^{\sigma/2}$, $p^\beta\le e$ for $p\le Y$, and $\beta\le1/2$. Thus the logarithm of the product is $O(\sum_{p\le Y}1/p)=O(\log\log Y)$ by Section 1. Both counts satisfy the claimed local bound.
