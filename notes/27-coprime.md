# 27. Shared prime factors in a short totient window

For integers $0\le h<a$ put

$$
S(a,h)=\{n\in\mathbb N:n\le a+h,\ \varphi(n)\ge a\}.
$$

**Theorem.** Suppose $h^2<12a$. If $n<m$ in $S(a,h)$ have a common prime factor, then for some prime $p$,

$$
n=p^2,\quad m=p(p+2),\quad h\ge3p,\quad h^2>9a. \tag{27.1}
$$

In particular $S(a,h)$ is pairwise coprime when $h^2\le9a$. The condition $h<a$ is automatic in this last range if $a>9$. The result includes primes and requires no ordering of the totients.

The [auxiliary Lean proof bundle](../formal/reduction-coprime.json) and [strict replay](../formal/reduction-coprime-replay.json) have (27.1) as their **entire local target**. The [main proof bundle](../formal/reduction-short.json) and [its separate replay](../formal/reduction-short-replay.json) concern Erdős 49. The main goal remains open.

## 1. Proof of the classification

If $d$ is a positive proper divisor of $z$, then $\varphi(z)+d\le z$. Indeed the divisors of $d$ and the singleton $z$ are disjoint subsets of the divisors of $z$. Sum the totients and use $\sum_{e\mid r}\varphi(e)=r$. In particular an even $z\in S(a,h)$ would satisfy $a\le z/2<a$.

Take any common prime $p$ and write $n=pu$, $m=pv$. Both cofactors are odd, so $v\ge u+2$. Also $u>1$ since otherwise $m\ge2n\ge2a$. We have

$$
h\ge m-\varphi(n)\ge u+2p.
$$

* If $p\nmid u$, then $a\le(p-1)(u-1)$ and $h\ge 3p+u-1=3(p-1)+(u-1)+3$. The arithmetic-geometric mean inequality gives $h>\sqrt{12a}$.
* If $p\mid u$ and $u>p$, then $p^2$ is a proper divisor of $n$. Thus $a\le pu-p^2$. Now $(u+2p)^2-12(pu-p^2)=(u-4p)^2\ge0$, a contradiction again.
* This leaves $u=p$. Here $a\le p^2-p$, so $h\ge3p$ and $9a<h^2$. If $v\ge p+4$ then $h\ge5p$, impossible. Oddness gives $v=p+2$.

For example $a=20$, $h=15$ admits $25,35$ with totients $20,24$. A uniform extension of pairwise coprimality to the entire range $h^2<12a$ would therefore be false.

## 2. Additional consequences in ordinary mathematics

In (27.1), $p+2$ must itself be prime. Indeed $3p\le h<a\le p^2-p$ implies $p\ge5$. If $p+2$ is composite it is odd and at least $9$, so $\varphi(p+2)\le p+2-\sqrt{p+2}\le p-1$ by the proper divisor bound. Multiplicativity gives $a\le\varphi(m)\le(p-1)^2$, forcing $h\ge4p-1>\sqrt{12a}$. Conversely any twin primes $p,p+2$ with $p\ge5$ give an example at $a=p^2-p$, $h=3p$. In particular the ratios $h^2/a$ in such examples approach $9$ **if** there are arbitrarily large twin primes.

At most one pair in the entire window can fail coprimality. If two different smaller endpoints $p^2<q^2$ occurred, then $q\ge p+2$ and $h\ge q(q+2)-(p^2-p)\ge7p+8$, contradicting $h^2<12a$. Thus the composite members have disjoint sets of prime factors after deleting at most one term.

The two exceptional terms have disjoint prime windows since $\varphi(p(p+2))=p^2-1$ and $p^2$ is composite. The adjacent-prime criterion of [Note 10](10-obstructions.md) shows that a minimal violation containing both must include a composite strictly between them. In particular **adjacent terms in every minimal violating block in this range are coprime**. Lack of common factors by itself does not supply the primes needed for the matching.

## 3. The reduction on the original target

Put $h=y-x$, $0\le x\le y$, and suppose $h^3<y^2$. Fact 22 of the main bundle proves that **all** composites $n\le y$ with $\varphi(n)\ge x$ are semiprimes. Here is a short proof with the same variables as the certificate. Write $p$ for the least prime divisor and $q=n/p$. Then $q\le n-\varphi(n)$, hence $q+(y-n)\le h$ and $y\le ph$. If $q$ is composite, $p^2\le q\le h$, giving the contradiction $y^2\le p^2h^2\le h^3$. Thus $q$ is prime. The exact cost $n-\varphi(n)$ is $p$ for a square and $p+q-1$ otherwise.

Fact 25 verifies that Fact 22 together with both of the following statements implies the original upper bound.

1. **Fact 23, open.** For $h^3<y^2$, the total number of products $pq\le y$ of two primes $p\le q$ with the cost just given at most $pq-x$ is at most $\pi(y)-\pi(x)$.
2. **Fact 24, open.** For $h^3\ge y^2$, a strict chain of composites at most $y$ with totients at least $x$ has length at most $\pi(y)-\pi(x)$.

The first requirement counts every eligible product, even those that cannot coexist in one chain. It is sufficient in that range and could be too strong. At $x=p^2-p$, $y=p^2$ it already requires a prime in $(p^2-p,p^2)$. No prime-gap hypothesis has been used to check Facts 22 or 25.

## 4. A failed relaxation of the count

One might overcount the possible totients of products of two distinct primes greater than three by using the two residue classes $0,4\bmod 12$ and the necessary discriminant bound $(y-t-1)^2\ge4t+4$ for $t=\varphi(pq)$, $pq\le y$. The number of such integers $x\le t<y$ can exceed $\pi(y)-\pi(x)$ even with $h^3<y^2$.

Take $M=\prod_{p\le29}p=6469693230$, $x=M^3$, $h=M^2$, $y=x+h$. For $x\le t<x+24h/25$ the squared left side is at least $M^4/625>4y+4$. The length is divisible by $12$, so exactly $4h/25$ integers there have the permitted residues. But $(x,y]$ comprises $M$ complete periods modulo $M$. It contains at most $M\varphi(M)=1021870080M<4h/25$ primes. This rules out the residue-class relaxation alone. It provides no counterexample to Fact 23 or to the original conjecture.
