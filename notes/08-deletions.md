# 8. Exact maximality after deleting a sparse set of composites

Let $f$ be the **unrestricted** strict maximum and put $\kappa=10^{-5}$. Write $S(x)=\#(S\cap[1,x])$ for a set of positive integers $S$.

**Theorem (working proof).** Fix any integer $r\ge1$. There is a single set $S$ of composite integers, independent of the cutoff $N$, with the following properties.

1. For every $N\ge2$, the strict maximum on $[1,N]\setminus S$ is $\pi(N)$.
2. Simultaneously for every $N\ge2$,

$$
0\le S(N)-(f(N)-\pi(N))\ll_r N^{1-\kappa}.
$$

In particular $S(N)\le (2\log 2+o(1))N/\log^2 N$, so the remaining integers have natural density one.

3. Apart from finitely many exceptions, the only deletions are from the **one prescribed layer** $2^r p$ with $p$ an odd prime, and from semiprimes $n=pq$ with $n^{0.475}<p\le q$, allowing $p=q$. Deletions satisfying $n^{0.475}<p\le q$ number $O_{\varepsilon,r}(N^{0.57+\varepsilon})$ through $N$ for every $\varepsilon>0$.

Using the [finite check](../checks/twenty-million.txt), we can keep **all** integers through $20\,000\,000$. With this choice, for $N\ge121$ every maximum chain on the remaining set consists of a maximum prefix through $121$ and every subsequent prime through $N$.

The lower bound in part 2 holds for every deletion set with part 1. Indeed deleting $S$ from a longest original chain loses at most $S(N)$ terms. The upper bound is additive. It does not imply relative optimality or the existence of any counterexample to the original problem. The proof gives no effective cutoff for the finite exceptions. It uses the written estimates in [Notes 1](01-concentration.md)–[3](03-envelope.md) and [5](05-short-blocks.md) and has no Lean certificate.

## 1. A supply of leaves that can be deleted safely

Use the dyadic intervals $J_n$, counting functions $D,L$, and running maximum $E$ from [Note 3](03-envelope.md). All intervals and leaves initially refer to the full infinite family $\mathcal D$. A nonleaf is an interval strictly containing another member.

For every inclusion-minimal nonleaf, protect one leaf inside it, for example the one with least right endpoint. Such minimal nonleaves are pairwise disjoint. Every nonleaf contains one of them, since a strict descent reduces the nonnegative layer index. Thus deleting any set of unprotected leaves keeps **every** original nonleaf a nonleaf. In the remaining family the leaves are exactly the original leaves that survived. This remains valid at each cutoff since every proper descendant ends strictly earlier than its containing interval.

Write $\Delta_I F=F(v)-F(u)$ for $I=(u,v]$. The number of protected leaves ending in $I$ is at most

$$
\Delta_I(D-L)+1.
$$

Their distinct minimal nonleaves end after $u$, and at most one of these disjoint intervals can cross $v$.

List all $2^r p$ in increasing order and mark every second one. Call a marked endpoint **eligible** if its interval is an unprotected leaf. On every full cell $I\subset (X,2X]$ of length $W=X^{0.98}$, as $X\to\infty$,

$$
\Delta_I D=(1+o(1))W/\log X,\qquad
\Delta_I L=(1+o(1))W/\log X.
$$

Indeed for $D$, sum the uniform short-interval prime number theorem as in Note 3, §5 over $j\le\lfloor3\log_2\log X\rfloor$. The remaining layers cost $O(W/(\log X)^3+\log X)$ even counting all possible integer cofactors. For $L$, repeat Note 3, §2 with any fixed number $m$ of layers. The finitely many pair sieves cost $O_m(W/\log^2 X)$ and give a lower coefficient $1-2^{-m}$ in the limit. Let $m$ tend to infinity after taking the lower limit. All estimates are uniform in the cell position.

The marked endpoints have local count $(2^{-r-1}+o(1))W/\log X$. Nonleaves and protected leaves together cost at most $2\Delta_I(D-L)+1=o(W/\log X)$. Thus for $\alpha=2^{-r-1}$ the eligible endpoints also have count $(\alpha+o(1))W/\log X$ in each cell.

## 2. Greedy deletion with a uniform budget

Set $s=1-\kappa$, fix a constant $A>0$ to be chosen, and leave an arbitrary fixed initial segment untouched. Subsequently, in increasing order of eligible endpoints $t$, delete $t$ precisely when the number already deleted is less than

$$
E(t)+At^s.
$$

Let $R$ be these deletions and $L_*(x)=L(x)-R(x)$ the resulting leaf count. Since the budget is increasing, we have

$$
R(x)\le E(x)+Ax^s+1=o(\pi(x))
$$

by Note 3. In every sufficiently large full cell the surviving leaf count is at least $(1-\alpha-o(1))W/\log X$, uniformly in the deletion decisions. In particular it exceeds $0.7 W/\log X$.

We claim that for every sufficiently large $x$,

$$
L_*(x)\le \pi(x)-(A/2)x^s+O(x^{0.98}). \tag{8.1}
$$

There are $\gg_r x/\log x$ eligible endpoints in $(x/2,x]$ by summing full cells. As $R(x)=o(\pi(x))$, there is a last eligible endpoint $y$ there that was **kept**. At this point the budget condition implies

$$
L_*(y)\le L(y)-E(y)-Ay^s\le\pi(y)-Ay^s.
$$

In $(y,x]$ all eligible endpoints were deleted. Each full cell in this interval contributes $(1-\alpha+o(1))W/\log(x/2)$ surviving leaves, less than its prime count for large $x$. The two boundary pieces cost $O(x^{0.98})$. This proves (8.1) since $y^s\ge x^s/2$.

## 3. Excluding long blocks

Consider any nonempty strict composite block from the remaining integers, with $a=\varphi(c_1)$, $x=c_k$, $h=x-a$ and weight $w=k-(\pi(x)-\pi(a))$ as in Note 5. Suppose $a<x/2$.

On $(a,2a]$ there are no selected dyadic terms because their totients would be below $a$. Apply the sparse bound from Note 3, §2 here. On $(2a,x]$ use the no-prime row of that table with $L_*$ in place of $L$. To justify the replacement, a pure dyadic cell costs its surviving leaf count plus at most one, by disjointness and the descendant property in Section 1. The sparse cells cost at most $0.55 W/\log X$ and fit inside the surviving leaf count. Hence

$$
w\le L_*(x)-\pi(x)+0.6\pi(2a)+0.4\pi(a)-L_*(2a)+C x^s.
$$

Here $C$ can be fixed independently of $A$. The cell estimates for the no-prime row used only the upper bound on the fraction eligible in each cell, valid for **any** decisions. The preliminary deletions and boundary costs are those of Notes 2–3.

Since $L_*(z)\sim\pi(z)$ by Section 1 and $R(z)=o(\pi(z))$, the three terms involving $a$ are bounded above by a constant that may depend on $A$. Fix $A>2C+2$. By (8.1) all sufficiently large such blocks have negative weight. Any further deletions preserve this conclusion since we bounded every possible block.

## 4. All possible short endpoints at once

For sufficiently large $x$, the intermediate range $x^{0.525}\le h\le x/2$ already has strictly negative weight by Note 5. Consider all sufficiently large endpoints $x$ of **any** composite block in the original integers with $h<x^{0.525}$ and $w\ge0$. Include these endpoints in a set $U$. Each is a semiprime $x=pq$, $p\le q$, by Note 5, and $x/p\le x-\varphi(x)\le h$ gives $p>x^{0.475}$.

In each range $X\le x<2X$, take one witnessing closed interval $[a,x]$ per such endpoint. Select pairwise disjoint intervals greedily in decreasing order of length, breaking ties arbitrarily. Each skipped interval meets a selected interval of at least its length, so is contained in the latter's concentric triple. Hence the number of endpoints is at most $\sum(3h+1)$ over the selected intervals.

For this selected family, Note 5, §4 gives

$$
\sum h\ll_\varepsilon X^{0.57+\varepsilon}.
$$

Indeed the packing argument there only uses disjointness and $\pi(x)-\pi(a)\le k=o(h/\log x)$ for each witness. The weak inequality suffices also for zero weight. Each interval supplies $\gg h/\sqrt X$ disjoint windows of length $\sqrt t$ starting at $t$, a positive fraction with a sufficiently small prime count. Apply [Järviniemi, Theorem 3.2](https://arxiv.org/pdf/2212.10965#page=11) to all these windows together. The witnesses need not come from one chain. Summing dyadically proves $U(N)\ll_\varepsilon N^{0.57+\varepsilon}$.

## 5. Combining the deletions

In the complement of $R\cup U$, every composite block ending above some fixed $B$ now has negative weight. Enlarge $B$ if necessary. Add to the deletions all composites up to $B$ to prove parts 1–3 without a finite computation. Indeed every block then has negative weight. Replacing $1$ by $2$ if necessary, [Note 5, §1](05-short-blocks.md) gives the upper bound and the primes give equality. The total deleted count is at most

$$
E(N)+O_r(N^s)\le f(N)-\pi(N)+O_r(N^s),
$$

by the lower bound of Note 3. This proves the additive estimate.

In detail, after the possible replacement, the size of a chain minus $\pi(N)$ is bounded above by the sum of **all** its block weights. The omitted prime intervals are disjoint, so each contributes its full cost. If every weight is nonpositive, even one negative block forces a strict loss.

For the stated option retaining the finite prefix, start both $R$ and $U$ above $M=20\,000\,000$ and take $B>M$. Add only the composites in $(M,B]$. For any block ending at $x\le M$, prepending all primes through $a$ gives a chain ending at $x$ of size $\pi(a)+k$. By the finite check this is at most $\pi(x)$, with equality at a composite endpoint possible only for $4,9,25,121$. All blocks ending above $M$ have negative weight or have been excluded. Thus every block has nonpositive weight, and a maximum chain can contain no composite above $121$. To attain $\pi(N)$ for $N\ge121$ it must have a maximum prefix through $121$ and use every later prime. The example at the end of [Note 7](07-effective.md) is retained.

## Finite test of the protection rule

[The Python check](../checks/protected.py) first truncates the dyadic family at one million and then protects one leaf per minimal nonleaf. It deletes every eligible endpoint of one layer at a time, and separately tries deleting all unprotected leaves together. At every prefix it checks both the survival of the original nonleaves and the strict optimum by a fresh subsequence computation. [The output](../checks/protected.txt) concerns this finite family only. Protection choices for the infinite family can depend on larger endpoints.
