# 7. An exact theorem for every cutoff on a restricted set

The stabilization result in [Note 6](06-long-blocks.md) permits an unspecified constant. Here we obtain zero excess and determine the last possible composite in a maximum chain, with an explicit restriction on the allowed integers.

## The statement

Set $B=10^7$, $\lambda=\log 2$, and for $n>B$ write

$$
V(n)=\max\left(8,\frac{\log n+\max(0,\log\log n-4)}{2\lambda}\right).
$$

Let $T$ contain every prime. It may include any integers up to $B$. Above $B$ allow the following composites, or any subset of them.

- The numbers $n=2^j p$, where $j\ge1$, $p$ is prime (including $2$), and $2^j\le V(n)$.
- A set $R$ of further composites $n>B$ satisfying $\varphi(n)\le n(1-1/\log n)$ and $\#(R\cap[1,x])\le x/(2\log^3 x)$ for every $x\ge B$.

**Theorem.** For every integer $N\ge2$ the strict maximum on $T\cap[1,N]$ is exactly $\pi(N)$. For every $N\ge121$, each maximum chain consists of a maximum chain through the cutoff $121$ followed by every prime in $(121,N]$. The cutoff $121$ is sharp uniformly over $T$.

This includes the complete layers $2p,4p,8p$ if we take the full permitted set, and the allowed number of layers grows without bound. For example $R$ can contain all even squares above $B$. They have totient at most $n/2$ and number at most $(\sqrt x-\sqrt B)/2+1$ through $x$. The latter is at most $x/(2\log^3 x)$ by comparison at $B$ and differentiation, using $2\sqrt x(1-3/\log x)>\log^3 x$ for $\log x\ge16$ (the ratio is increasing).

The result uses a finite computation and explicit published prime bounds. It has no Lean certificate. Arbitrary large odd prime squares are outside these hypotheses, so this theorem leaves a necessary obstruction for the original problem.

## 1. The finite part

[The C++ check](../checks/check.cpp) computes $\varphi(n)$ by sieving and $\pi(n)$ from $\varphi(n)=n-1$ for $n\ge2$. For each $n$ in increasing order it replaces the first entry at least $\varphi(n)$ in a sorted list of minimum final totients, appending when no such entry exists. Slot $k$ (numbered from one) stores the least last value for a strict subsequence of length $k$. Indeed the preceding slot, when present, is strictly smaller than the new value, and the replaced slot could not previously end a subsequence extendible by that value. Thus the changed slot gives the best length **ending at** $n$, and the list length gives the best length **through** $n$.

[The 20 million run](../checks/twenty-million.txt) verifies equality with $\pi(n)$ for every $2\le n\le 2B$. The only composite endpoints attaining that length are $4,9,25,121$. A second recurrence using a prefix-maximum tree checks each composite endpoint. For $S_J(x)=\sum_{i=1}^J\pi(x/2^i)$ the sieve also gives

$$
\pi(B)=664579,\qquad S_3(B)=628054,\qquad S_4(B)=679040.
$$

The next sections prove that no eligible composite endpoint above $2B$ can attain $\pi(x)$.

## 2. A uniform margin for the dyadic count

Fix $x>2B$ and put $u=\log x$, $J=\lfloor\log_2 V(x)\rfloor$, $T_0=2^J$. We claim

$$
\pi(x)-S_J(x)>\frac{x}{2u^3}+
\begin{cases}36525 & J=3,\\0& J\ge4.\end{cases} \tag{7.1}
$$

Use [Dusart, Theorem 6.9, (6.6)–(6.7)](https://arxiv.org/pdf/1002.0442#page=9). In our range the lower bound is

$$
\pi(x)\ge\frac{x}{u}\left(1+\frac1u+\frac{2}{u^2}\right)
=\frac{x}{u-1}+\frac{x}{u^3}\left(2-\frac{u}{u-1}\right).
$$

**Small layers.** For $J=3,4$, each $x/2^i$ exceeds $60184$, so

$$
\frac{S_J(x)}{x/(u-1)}\le\sum_{i=1}^J 2^{-i}\frac{u-1}{u-i\lambda-1.1}.
$$

The right side decreases in $u$ and increases in $\lambda$ when regarded as independent variables. For $J=3$, $u>16$ gives an upper bound below $0.96$. For $J=4$, $u\ge32\lambda$ since $u<32\lambda$ would give $\log u<4$ and $V(x)<16$. Substituting $u=32(0.69314)$ and $\lambda=0.69315$ gives a bound below $0.999964$. These rational checks and those below are in [constants.py](../checks/constants.py). The lower-bound correction $2-u/(u-1)$ exceeds $0.93$, and $0.04x/(u-1)>36525$ for $x>2B$ by monotonicity. This proves (7.1) here.

**Larger layers.** Let $J\ge5$. We have $u\ge64\lambda$ (otherwise $\log u<4$) and $T_0\le 2u$. Thus $x/T_0\ge e^u/(2u)>2953652287$. Apply the upper bound (6.7) to every $x/2^i$, with coefficient $2.334$ in place of $2$ in the preceding expansion. Write $b=i\lambda$, $t=b/u$ and $s=J\lambda/u$. In units of $x/(2^i u)$, the individual upper bound is

$$
\frac1{1-t}+\frac1{u(1-t)^2}+\frac{2.334}{u^2(1-t)^3}
=1+\frac{1+b}{u}
+\frac1{u^2}\left(\frac{b^2}{1-t}+\frac{b(2-t)}{(1-t)^2}+\frac{2.334}{(1-t)^3}\right).
$$

Summing with weights $2^{-i}$ and using $\sum_{i=1}^J i/2^i=2-(J+2)/T_0$ and $\sum_{i\ge1} i^2/2^i=6$ gives, for $y=u/T_0$ and $\delta=2\lambda T_0-u$,

$$
\frac{u^3}{x}(\pi(x)-S_J(x))
\ge y\left(1+(J+2)\lambda-\delta\right)+2-
\left(\frac{6(0.7)^2}{1-s}+\frac{4(0.7)}{(1-s)^2}+\frac{2.334}{(1-s)^3}\right).
$$

If $\delta\le0$, then $y\ge2\lambda$ and $s\le J/2^{J+1}<0.08$. The bound exceeds $1.38(1+7(0.69))+2-9.502>0.54$.

If $\delta>0$, then $0<\delta\le\log u-4$, so $u>e^4$ and $J\ge6$. We have $u<1.4T_0$, hence $y\ge1.38-(0.34+0.7J)/2^J>1.3$ and $s<0.052$. Also

$$
1+(J+2)\lambda-\delta\ge5+2\lambda-\log y>5+1.38-0.34.
$$

This gives a bound greater than $1.3(5+1.38-0.34)+2-8.96>0.89$. Thus (7.1) holds in all cases.

## 3. Exact induction

Proceed by strong induction on the endpoint $x$ above $2B$. A chain omitting $x$ has the required bound by induction. If $x$ is prime, removing it costs only the new prime in $\pi(x)$. Suppose the chain ends at a composite $x$.

If it has no selected prime above $B$, then its prefix through $B$ has at most $\pi(B)$ terms and the rest has at most $S_J(x)-S_J(B)+\#(R\cap[1,x])$ terms, since $V$ is increasing. By Section 1 and (7.1) the total is strictly less than $\pi(x)$.

Otherwise let $a>B$ be the last selected prime. The prefix through $a$ has size at most $\pi(a)$ by induction, and the remaining terms have totient at least $a$. If $a\le x/2$, then every subsequent dyadic term $n$ satisfies $n\ge2a$ since it is even. Moreover $S_J(2a-1)\ge\pi(a)$, as the first summand counts all primes through $a-1$ and the second counts at least one. Consequently the whole chain has length at most

$$
\pi(a)+S_J(x)-S_J(2a-1)+\#(R\cap[1,x])<\pi(x).
$$

If $a>x/2$, the entire suffix belongs to $R$. In particular $a\le\varphi(x)\le z=x(1-1/u)$. As $\log(1-1/u)>-0.07$ for $u>16$, Dusart (6.6) yields

$$
\pi(x)-\pi(a)\ge\pi(x)-\pi(z)
\ge\frac{x(0.83u-1)}{u(u-1)(u-1.17)}>\frac{x}{2u^3}.
$$

This again exceeds the size of the suffix. Induction proves the upper bound and strict loss at every composite endpoint $x>2B$. The primes attain the bound.

In a maximum chain, truncating at any selected term $n\ge2$ that is followed only by primes must leave at least $\pi(n)$ terms. The finite check and induction therefore exclude any composite above $121$ in a maximum chain. Equality requires every prime above that cutoff and an optimal prefix. For sharpness, in the full permitted set take all primes through $110$ and then $121$. Its totient is $110$, and $113$ is the only prime in $(110,121]$. This gives a maximum chain ending at $121$.

## Reproduction

~~~sh
c++ -std=c++17 -O2 checks/check.cpp -o check49
./check49 20000000
python3 checks/constants.py
~~~
