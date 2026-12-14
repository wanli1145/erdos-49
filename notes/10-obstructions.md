# 10. Minimal obstructions and an exact formula with prime squares

We work with strict chains. A block is a nonempty list of composites $c_1<\cdots<c_k$ with strictly increasing totients. Put $a=\varphi(c_1)$, $x=c_k$ and $w=k-\pi(x)+\pi(a)$. By [Note 5](05-short-blocks.md), the original question is equivalent to $w\le0$ for every block.

## 1. The shortest possible failures

A block has positive weight and no proper nonempty positive subblock if and only if $(a,x]$ contains exactly $k-1$ primes $r_1<\cdots<r_{k-1}$ and

$$
\varphi(c_{i+1})< r_i < c_i \qquad(1\le i<k).
$$

The criterion includes an empty prime interval when $k=1$. For $k>1$, the first $k-1$ terms of a minimal failure force at least $k-1$ primes, and positivity forces at most that many. Each prefix of $i$ terms needs $i$ primes through $c_i$, so $r_i<c_i$. The suffix starting at $c_{i+1}$ needs $k-i$ primes above $\varphi(c_{i+1})$, so $r_i>\varphi(c_{i+1})$.

Conversely, remove any one term $c_j$. Match $c_i$ with $r_i$ for $i<j$ and with $r_{i-1}$ for $i>j$. Each representative lies strictly between the totient and the number. These distinct representatives also serve any further subchain. Hence even minimality under arbitrary term deletion follows. In particular **every minimal obstruction has excess exactly one**.

### Checked equivalence

[The Lean theorem erdos49_linked_blocks](../formal/Reduction.lean) proves that the original bound holds if and only if there is no block with excess one and these adjacent representatives of the prescribed ranks. The proof uses strong induction on $x-a$. A shortest violating window must contain its right endpoint as a selected term. Increasing $a$ or decreasing $x$ by one shows that the first totient equals $a$ and the excess is one. The two smaller windows on either side of each cut give the inequalities for the prime of rank $\pi(a)+i$. When there is just one selected composite the adjacency condition is vacuous. Ruling out those windows is still required. The remaining quantitative results below are written arguments.

## 2. A quantitative restriction on arbitrary positive blocks

Take any set $T$ allowed by [Note 7](07-effective.md), with $B=10^7$, layers $2^j p$ bounded by $2^j\le V(n)$, and sparse remainder $R$. Write

$$
F(x)=2\sqrt x+\frac{x}{100\log^3 x}.
$$

**Dichotomy.** Every positive block in the full integers ends at $x>2B$ and satisfies one of the following.

* If $x-a<x/\log x$, every term is outside $T$.
* Otherwise more than $F(x)$ terms are outside $T$.

The finite assertion follows by prepending all primes through $a$ and using the [finite check](../checks/twenty-million.txt). In the first case each term $n$ satisfies $n>a>B$ and $\varphi(n)\ge a>x(1-1/\log x)$. The function $t(1-1/\log t)$ is increasing here. This excludes $R$ and every allowed even layer term.

For the second case put $u=\log x$ and suppose at most $F(x)$ terms are outside $T$. Their count plus the number from $R$ is at most

$$
M(x)=2\sqrt x+0.51x/u^3.
$$

For $J=\lfloor\log_2 V(x)\rfloor$ and $S_J(t)=\sum_{i=1}^J\pi(t/2^i)$, the estimates of Note 7, §2 give

$$
\pi(x)-S_J(x)>M(x)+36525\,\mathbf 1_{J=3}.
$$

Indeed when $J=3$ the margin exceeds $0.04x/(u-1)+0.93x/u^3$ and [Note 9, §3](09-windows.md) covers $2\sqrt x+36525$ from the first term. For $J=4$ the coefficient of $x/u^3$ exceeds $0.93$, and for $J\ge5$ it exceeds $0.54$. Use $\sqrt x/u^3$ increasing and respectively $x\ge2^{32},2^{64}$ with $0.42\cdot 2^{16}>2\cdot23^3$ and $0.03\cdot2^{32}>2\cdot45^3$.

If $a\le B$, the primes through $a$ and the block terms through $B$ form a chain of length at most $\pi(B)$. Thus

$$
\pi(a)+k\le\pi(B)+S_J(x)-S_J(B)+M(x)<\pi(x),
$$

using $\pi(B)-S_3(B)=36525$ and $\pi(B)<S_4(B)$. For $B<a\le x/2$ every layer term in the block is at least $2a$, so

$$
\pi(a)+k\le\pi(a)+S_J(x)-S_J(2a-1)+M(x)<\pi(x)
$$

because $S_J(2a-1)\ge\pi(a)$. For $x/2<a\le x(1-1/u)$ there are no layer terms, and Note 7, §3 yields

$$
\pi(x)-\pi(a)\ge\frac{(0.83u-1)x}{u(u-1)(u-1.17)}
>(0.83u-1)x/u^3>M(x).
$$

For the last step $u>16$ and $\sqrt x/u^3>4400/17^3$ suffice. Every case contradicts positivity.

## 3. Adding sparse families without changing their excess

Let $\mathbb P$ be the primes and $Q$ any set of composites. Assume for every $x>2B$ that the longest strict chain **in $Q$ alone** through $x$ has length at most $F(x)$. Then

$$
f_{T\cup Q}(N)=f_{\mathbb P\cup Q}(N)\qquad(N\ge2).
$$

Indeed the second case in the dichotomy is impossible for a positive block in $T\cup Q$. By the first case such a block lies entirely in $Q$. Now use the exact disjoint-block accounting of Note 5. All positive blocks available on the left can also be used on the right, and inclusion gives the opposite inequality. This argument requires no control over interactions between distinct blocks beyond that accounting.

In particular let $Q$ be the set of all prime squares. The condition holds since $\#(Q\cap[1,x])\le\sqrt x$. By [Note 4](04-exact.md),

$$
\boxed{f_{T\cup Q}(N)=\pi(N)+\#\{p\le\sqrt N:\ p\text{ prime},\ \pi(p^2)=\pi(p^2-p)\}.}
$$

In this family the only possible excess comes from empty prime-square windows, even when the full set of allowed layers and $R$ is retained. No prime-gap conjecture is used to derive the formula. Proving the extra term always vanishes remains open.

The same reduction applies with $Q$ the set of all perfect powers, by [Note 9, §2](09-windows.md). It leaves the problem on primes and perfect powers themselves. The arguments in this note are written proofs, with the finite input of Note 7.
