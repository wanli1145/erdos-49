# 19. Counting changes of factors between successive terms

This working proof improves the short-block estimate in [Note 14](14-short.md) using only elementary counting for the local bound. There is no Lean certificate for the analytic results. The separate [MathResearch 2.1 certificate](../formal/reduction-branch.json) and [replay](../formal/reduction-branch-replay.json) concern exact logical reductions.

## 1. An elementary bound

Let $c_1<\cdots<c_k=x$ be composites with strictly increasing totients. Set $a=\varphi(c_1)$ and $h=x-a$. If $h<x^{0.525}$, then

$$
k\ll h x^{-1/8}. \tag{19.1}
$$

This improves the saving $138/1549$ of Note 14. More generally, the local argument only needs integer pairs $p>q$ with $q$ sufficiently large compared with $x^{1/8}$, and with $u=pq$ and $v=(p-1)(q-1)$ increasing together inside $[x-h,x]$.

Take $x$ sufficiently large. We have $h\ge\sqrt x$ by the least prime factor of $x$. Each prime dividing any term $n$ is at least $n/h>x^{0.475}/2$, since $n-\varphi(n)\le h$. Hence all terms are products of two primes, counting multiplicities. Prime squares cost $O(1+h/\sqrt x)$ by spacing. For a remaining term use $p>q$ prime and the coordinates $u,v$ above.

For clarity we work initially with a variable $W$ in the range $x^{1/8}\le W\le x^{1/6}$ and set $D=\sqrt x/W$. Discard terms with $p-q\le D$. Such a $q$ lies between $\sqrt{x-h}-D$ and $\sqrt x$, and for each such $q$ there are $O(1+h/\sqrt x)$ possible $p$. The total cost is

$$
O((D+h/\sqrt x)(1+h/\sqrt x))=O(h/W).
$$

Now take consecutive terms of the **remaining subsequence**. At most $2h/W$ steps have either coordinate change greater than $W$, by telescoping. Call all other steps close. It remains to count close steps, since the number of remaining terms is at most one plus the number of steps.

## 2. Two small integer parameters

The two factors must move in opposite directions in a close step, as changing just one of them by one already changes the product by more than $W$. Orient the step so that the larger factor increases, reversing time if necessary. Write the two pairs as

$$
(p,q),\qquad (p+r,q-s),\qquad r,s\ge1.
$$

The signed differences $\Delta u,\Delta v$ have the same sign and absolute values at most $W$. Therefore

$$
m=r-s=\Delta u-\Delta v,\quad |m|\le W,\quad
m(q-s)=s(p-q+s)+\Delta u .
$$

Since $p-q>D>W$, this implies

$$
1\le m\le W,\qquad 1\le s\le 2W\sqrt x/D=2W^2,\qquad r=s+m. \tag{19.2}
$$

The gain comes from bounding the number of base points per change of factors, without separately counting the possible product differences.

Partition the base products $pq$ into $O(h/\sqrt x)$ intervals of width $\sqrt x$. Fix such an interval and $m,s$. For two possible bases $(p,q),(p',q')$,

$$
|r(q-q')-s(p-p')|\le2W,\qquad |pq-p'q'|\le\sqrt x.
$$

The first inequality follows by subtracting the product changes $rq-sp-rs$. The identity

$$
(rq'+sp)(q-q')=q'\big(r(q-q')-s(p-p')\big)+s(pq-p'q')
$$

gives $|q-q'|\le 2W/r+\sqrt x/p\le 2W/r+2$. For each fixed $q$, the bound $|rq-sp-rs|\le W$ leaves at most $1+2W/s$ possible $p$. Each base and shift determines both terms, so it counts at most one step.

In particular, for any $1\le Y\le2W^2$ the cost of all steps with $s\le Y$ per interval is

$$
\begin{aligned}
&\ll\sum_{1\le m\le W}\sum_{1\le s\le Y}
(1+W/(m+s))(1+W/s)\\
&\ll WY+W^2\log^2(2W).
\end{aligned}\tag{19.3}
$$

For the last term of the product use $\sum_{m\le W}1/(s+m)\ll\log(2W)$. The same estimate holds up to any fixed constant multiplier on $Y$ with the range cut off as in (19.2).

Taking $W=x^{1/8}$ and $Y=2W^2$ gives $O(W^3)$ steps per interval. Multiplying by $O(h/\sqrt x)$ and adding the discarded terms and large steps proves (19.1).

## 3. Consequence for the excess

The total positive weight from blocks of this type in any strict chain through $N$ is

$$
O_\varepsilon(N^{89/200+\varepsilon}).
$$

Indeed in a dyadic range $X\le x<2X$, positive blocks satisfy $\pi(x)-\pi(a)<k=o(h/\log x)$, and their closed intervals are disjoint. The argument of [Note 5, §4](05-short-blocks.md) using [Järviniemi, Theorem 3.2](https://arxiv.org/pdf/2212.10965#page=11) gives $\sum h\ll_\varepsilon X^{0.57+\varepsilon}$. Multiply by the local saving and sum the dyadic ranges. This last step uses an external analytic theorem. No estimate for the total weight of long blocks follows here.

## 4. What was verified in Lean

For the same exact target in [problem.json](../problem.json), the 2.1 branch replay verifies these five statements. They overlap previously published Lean work. We do not count them as five further discoveries.

| Certificate | Statement |
|---|---|
| Fact_6 | The composite sequence inequality implies the original upper bound. |
| Fact_9 | The number of selected primes through a selected nonprime is bounded by the prime count through its totient. |
| Fact_11 | The original upper bound implies a prime in every prime-square window. |
| Fact_13 | The original upper bound implies a prime in every composite window starting at its totient. |
| Fact_16 | No selected term is a prime in the open window of another selected term. |

The first implication is now a certified route to the goal in the study. Its hypothesis, node 5, is still open. Fact_9 was recovered by local repair. Facts 6, 11 and 13 use closed proof submissions including the needed local equivalence, and Fact_16 is the earlier automatic result. The old matching route at node 8 still uses a bounded quantifier unsupported by the engine's statement parser. [Reduction.lean](../formal/Reduction.lean) contains the separately checked matching argument with expanded quantifiers. The main target has no certificate.

### Update after the matching reduction

The [six-certificate bundle](../formal/reduction-sequence.json) retains the five certificates above and adds Fact_19. Its [independent replay](../formal/reduction-sequence-replay.json) checks the statements and axiom sets against the unchanged target. The two verified implications on the active route are now

$$
\text{distinct prime representatives for composite sequences (18)}
\ \Longrightarrow\ \text{sequence inequality (5)}
\ \Longrightarrow\ \text{original upper bound (1)}.
$$

Fact_19 proves the first arrow. Suppose each term $c_i$ of a strict composite sequence can be assigned a different prime $q_i$ satisfying $\varphi(c_i)<q_i\le c_i$. Then all representatives lie in $(\varphi(c_1),c_k]$. Their image together with all primes through $\varphi(c_1)$ is a disjoint union inside the primes through $c_k$. Taking cardinalities gives the inequality. Fact_6 proves the second arrow.

The existence assertion (18) is still unproved. Indeed the original upper bound would itself imply it by restricting the matching argument of [Note 4](04-exact.md) to composites. The certificate isolates the precise assumption required by this route. The six checks overlap earlier work and do not establish the main goal.
