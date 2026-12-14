# 9. A test for counterexamples using primes on either side of a square

Put $B=10^7$. In addition to every integer through $B$, allow every prime and the layers

$$
n=2^j p,\qquad j\ge1,\quad p\ \text{prime},\quad 2^j\le V(n)
$$

for $n>B$, with $V$ as in [Note 7](07-effective.md). Call the remaining composites above $B$ the extras. For each $m\ge2$ split the integers from $m^2$ to $(m+1)^2-1$ into two cells

$$
F_m=[m^2,m(m+1)),\qquad G_m=[m(m+1),(m+1)^2).
$$

**Proposition.** Suppose there is a prime in each of the open intervals

$$
(m(m-1),m^2),\qquad (m^2,m(m+1))\qquad(2\le m\le H).
$$

Then for $2\le N\le H^2$ the strict maximum is $\pi(N)$ if the allowed extras satisfy either rule below.

1. In **each** of $F_m,G_m$ allow at most one arbitrary extra.
2. Allow at most one arbitrary extra per $F_m$, and also allow all nonsquare perfect powers anywhere. In particular, choosing the squares as the first-cell extras allows **every perfect power**.

Here $H$ is an integer. The [published computation of Sorenson and Webster, Research in Number Theory 11, 4 (2025)](https://doi.org/10.1007/s40993-024-00589-4) supplies the interval input up to $H=70\,500\,000\,000\,000$. Their indexing pairs the upper interval for $m$ with the lower interval for $m+1$. The lower interval for $m=2$ contains $3$. Thus the applicable cutoff using that computation is

$$
H^2=4\,970\,250\,000\,000\,000\,000\,000\,000\,000.
$$

This is a **restricted** consequence relying on their computation. Our own full-prefix test runs to $20\,000\,000$. The interval input for all $H$ is Oppermann's conjecture, which we do not assume beyond the stated range. The result here concerns maximum size only. It does not extend the last-composite bound of Note 7.

**Consequence for the original problem.** Any chain beating the primes in this range must select at least two extras in a single cell. It must also select an extra that is not a perfect power. In particular, a single composite can never witness a violation of the local inequality in [Note 4](04-exact.md) in this range. These conclusions follow by taking just the extras in the proposed chain as the allowed ones. For the singleton case prepend the primes up to the first totient.

## 1. A prime available to each cell

For a composite $n>B$, with $m=\lfloor\sqrt n\rfloor$, we have

$$
\varphi(n)\le
\begin{cases}
m(m-1) & n\in F_m,\\
m^2 & n\in G_m.
\end{cases}
$$

A prime square has $\varphi(m^2)=m(m-1)$. For a product of two distinct primes the deficit $n-\varphi(n)$ is their sum minus one, at least $2\sqrt n-1$. With at least three prime factors counted with multiplicity, the least factor $p$ satisfies $p\le n^{1/3}$, so the deficit is at least $n/p\ge n^{2/3}>2\sqrt n$. In the first cell use $n\le m^2+m-1$ and $\sqrt n\ge m$. In the second use $n\le m^2+2m$ and $\sqrt n>m$, giving $\varphi(n)<m^2+1$.

Assign to $F_m$ a prime in $(m(m-1),m^2)$ and to $G_m$ a prime in $(m^2,m(m+1))$. For the assigned prime $q$ and every composite $n>B$ in its cell, $\varphi(n)<q<n$. All these assigned primes are distinct, since the open intervals are disjoint.

## 2. Counting all extras

For every real $x>2B$, in either rule there are at most $2\sqrt x$ allowed extras through $x$. The first rule is immediate. For the second, at most $\sqrt x$ come from the first-cell choices. Every nonsquare perfect power can be represented as $b^e$ for an integer $b\ge2$ and an odd prime $e\le\log_2 x$. The total from these is at most

$$
x^{1/3}+(\log_2 x)x^{1/5}<\sqrt x.
$$

In fact $x>2^{24}$, and for $x\ge2^{24}$ we have

$$
4x^{-1/6}+(\log_2 x)x^{-3/10}<1/2. \tag{9.1}
$$

Both terms decrease there and their sum at $2^{24}$ is at most $1/4+24/128$.

## 3. Paying for the extras in a long suffix

We adapt [Note 7, §§1–3](07-effective.md). Use its notation $u=\log x$, $J=\lfloor\log_2 V(x)\rfloor$ and $S_J(x)=\sum_{i=1}^J\pi(x/2^i)$. For $x>2B$ its bounds give

$$
\pi(x)-S_J(x)>2\sqrt x+
\begin{cases}36525&J=3,\\0&J\ge4.\end{cases}
$$

Indeed for $J=3$, the margin $0.04x/(u-1)$ suffices. After division by $\sqrt x$ its left side increases, and $2+36525/\sqrt x$ decreases. At $2B$ use $\log(2B)<17$ and $4400<\sqrt{2B}<4500$. For $J\ge4$ we have $x\ge2^{32}$, where $x/(2u^3)>2\sqrt x$ since $\sqrt x/u^3$ increases and $2^{16}>4\cdot23^3$.

Proceed by strong induction on the cutoff $x$. The [finite check](../checks/twenty-million.txt) supplies all cases through $2B$. If the chain omits $x$ or $x$ is prime, use the previous cutoff. Suppose $x$ is a selected composite.

If no selected prime exceeds $B$, there are at most $\pi(B)+S_J(x)-S_J(B)+2\sqrt x$ terms. This is less than $\pi(x)$ by the margin above and the values of $S_3(B),S_4(B)$ in Note 7. Otherwise write $a>B$ for the last selected prime. The selected prefix through $a$ has at most $\pi(a)$ terms by induction. Every suffix term has totient at least $a$. Thus any allowed layer term there is even and at least $2a$. If $a\le x/2$ the total size is bounded by

$$
\pi(a)+S_J(x)-S_J(2a-1)+2\sqrt x<\pi(x),
$$

since $S_J(2a-1)\ge\pi(a)$.

## 4. Matching a short suffix

It remains to handle $a>x/2$. The entire suffix consists of extras. Each cell prime assigned in Section 1 to a selected extra is in $(a,x]$. Under the first rule these primes are distinct and cover the suffix.

Under the second rule pay for the arbitrary first-cell choices with their assigned primes. If a selected term admits both descriptions, count it only once. To pay for the remaining nonsquare powers, use the unused second-cell primes in $(m^2,m(m+1))$ with

$$
\sqrt a\le m\le\sqrt x-1.
$$

There are at least $\sqrt x-\sqrt a-2\ge h/(2\sqrt x)-2$ such indices for $h=x-a$. Each of their open intervals lies in $(a,x]$.

If a power $n=b^e$ occurs with odd prime exponent $e$, a prime dividing $b$ implies $n-\varphi(n)\ge n^{1-1/e}$. As $t-t^{1-1/e}$ increases for $t\ge1$,

$$
a\le\varphi(n)\le x-x^{1-1/e},\qquad h\ge x^{1-1/e}.
$$

For each exponent that occurs, the number of powers in $(a,x]$ is at most

$$
1+x^{1/e}-a^{1/e}\le1+h/x^{1-1/e}\le 2h/x^{1-1/e},
$$

using $(a/x)^{1/e}\ge a/x$. Splitting off $e=3$ and bounding the number of odd prime exponents $e\ge5$ by $(\log_2 x)/2$ gives a total at most

$$
2h/x^{2/3}+(\log_2 x)h/x^{4/5}.
$$

If any such power occurs then $h\ge x^{2/3}$. Consequently (9.1) makes this last upper bound strictly less than $h/(2\sqrt x)-2$. There are enough unused primes, as claimed. This proves the upper bound in both cases. All primes are permitted, so equality follows.
