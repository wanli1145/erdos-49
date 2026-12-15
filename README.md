# Erdős 49 · Strictly increasing totients

For $N\ge 2$, let $f(N)$ be the largest size of a subset of $\{1,\ldots,N\}$ on which Euler's totient is strictly increasing in the usual order. Is $f(N)=\pi(N)$ for **every** $N\ge 2$?

**Status — partial results.** This repository records an AI-assisted research investigation initiated by wanli1145. The proofs here are working mathematical arguments produced and checked with AI assistance. They have no peer review. No priority or solution of the exact conjecture is claimed.

[Read the six-page working paper](output/pdf/erdos49.pdf) · [TeX source](paper/erdos49.tex) · [Lean proofs](formal/Reduction.lean)

**Full-prefix computation.** [Note 18](notes/18-computation.md) reports $f(N)=\pi(N)$ at **every** cutoff from $2$ through $10^{10}$. Only $4,9,25,121$ are composite endpoints of chains reaching the optimum at their own cutoff in this range. Combining the scan with [Note 17](notes/17-interval.md) and published prime-gap data, any counterexample up to $4\cdot10^{18}$ must contain a subblock of at least 3030 selected composites in an interval $((\sqrt x-1)^2,x]$. The search for unrestricted counterexamples above $10^{10}$ remains open.

## Main estimate

The working proof below gives the unrestricted strict bound

$$
0\le f(N)-\pi(N)\le (2\log 2+o(1))\frac{N}{\log^2 N}.
$$

The second-order upper bound also holds for nondecreasing chains by Note 3, §5. The exact question concerns strict chains only.

More precisely, if $L(b)$ is the strict maximum restricted to numbers $2^j p$ with $j\ge 1$ and $p$ an odd prime, the excess differs from $\max_{0\le b\le N}(L(b)-\pi(b))$ by $O(N^{29/40}/(\log N)^\delta)$, where $\delta=\log 2/(2\log 3)$. [Note 26](notes/26-logarithm.md) supplies the logarithmic saving over [Note 13](notes/13-reduction.md). The proof gives an explicit formula for $L$ in terms of primes in dyadic intervals. The error can still contain a counterexample.

## Keeping a set of density one

[Note 8](notes/08-deletions.md) constructs **one set of composites** $S$ whose removal makes the maximum exactly $\pi(N)$ simultaneously for every $N\ge2$. The [sharper argument in Note 16](notes/16-density.md) can preserve every prime square as well, with excess exactly equal to the number of empty prime-square windows. For equality with the primes, also remove the empty-window squares. Writing $S(N)$ for the number removed through $N$,

$$
0\le S(N)-(f(N)-\pi(N))\ll N^{29/40}/(\log N)^\delta.
$$

In particular $S(N)\le(2\log2+o(1))N/\log^2 N$. Except for finitely many terms, one may confine the deletions to twice a prime and $O_\varepsilon(N^{0.57+\varepsilon})$ nearly balanced semiprimes. This existence argument gives no explicit cutoff for the exceptions. The exact question requires that no removals be needed.

## An effective result with restrictions

[Note 7](notes/07-effective.md) proves equality for every cutoff on a restricted set, using explicit prime estimates and a finite calculation. One example allows **every integer through ten million**, all primes, the complete layers $2p,4p,8p$, every even square, and further layers $2^j p$ up to an explicit growing threshold. On these sets, every maximum chain for $N\ge121$ consists of a maximum prefix through $121$ followed by all subsequent primes. The example ending at $121$ makes this threshold sharp. General composites outside the permitted set remain an obstruction to the original problem.

[Note 9](notes/09-windows.md) uses the [published Oppermann computation of Sorenson and Webster](https://doi.org/10.1007/s40993-024-00589-4). Up to $N=4.97025\cdot10^{27}$, the primes remain maximal if we allow all integers through ten million, the indicated layers and **all perfect powers**. Another consequence excludes every singleton composite obstruction in that range. A violation requires at least two selected composites outside the base family in one of the cells $[m^2,m(m+1))$ or $[m(m+1),(m+1)^2)$. This uses external verification of prime intervals. [Note 18](notes/18-computation.md) increases the arbitrary initial segment in Note 7 to $2^{32}$ for all cutoffs. Up to $4\cdot10^{18}$ the enlarged family can simultaneously include every perfect power, the neighbors of every square and any 3000 further composites.

## Further results on the two obstructions

* **Short blocks.** For $h=x-\varphi(c_1)<x^{0.525}$, [Note 23](notes/23-average.md) bounds the length of a composite block ending at $x$ by $O_\varepsilon(hx^{-4/27+\varepsilon})$. [Note 20](notes/20-semiprimes.md) shows that a saving beyond $1/6$ is impossible for this general class.
* **Long blocks.** For any set containing the primes, [Note 25](notes/25-cutoff.md) excludes sufficiently large long blocks of nonnegative weight when its dyadic terms $n=2^jp$ eventually satisfy $2^j\le(\log n+2\log\log n-2)/(2\log 2)$. Other factorizations may be unrestricted here. With the additional semiprime exclusion in that note, the excess stabilizes. [Note 24](notes/24-model.md) concerns artificial sets and the limits of available counting arguments.

## Research notes

1. [Concentration on a single large prime factor](notes/01-concentration.md). A uniform elementary lattice estimate for two large prime factors, including factors of similar size. It applies even to nondecreasing totient chains.
2. [Local density away from two slopes](notes/02-local.md). Separates prime and dyadic terms from a sparser remainder.
3. [The reduction and second-order bound](notes/03-envelope.md). Counts disjoint dyadic intervals and uses the last selected dyadic term to compare the entire strict chain with the primes.
4. [The exact local criterion](notes/04-exact.md). Lean checks the equivalence with the original upper bound and the necessary prime-square condition. It also proves this condition is sufficient when composites are restricted to prime squares. It also checks both directions of the equivalence with the existence of distinct prime representatives. The analytic estimates have no Lean certificate.
5. [Short blocks](notes/05-short-blocks.md). A sufficiently large block ending at $x$ cannot have positive weight when its interval length lies between $x^{0.525}$ and $x/2$. The contribution of shorter positive blocks in one chain is $O_\varepsilon(N^{73/150+\varepsilon})$.
6. [Long blocks](notes/06-long-blocks.md). We obtain an unconditional stabilization result under two explicit exclusions. A separate conditional theorem gives the same short-block bound for the entire unrestricted excess assuming three prime-pair asymptotics.
7. [An effective theorem for every cutoff](notes/07-effective.md). Explicit assumptions, numerical margins and exact induction for the restricted set.
8. [Deleting a sparse set of composites](notes/08-deletions.md). The deletions outside nearly balanced semiprimes and finite exceptions may be taken from any one prescribed dyadic layer.
9. [Matching composites to primes around squares](notes/09-windows.md). Two finite-range results and a necessary pattern for any counterexample in that range.
10. [Minimal failures and sparse extensions](notes/10-obstructions.md). In the family of Note 7 augmented with every prime square, the excess equals the number of empty prime-square windows through the cutoff.
11. [Odd integers near totient ratio one half](notes/11-odd.md). Uniformly for $2\le T\le X$ there are $O(X/\sqrt T)$ odd integers through $X$ with $|2\varphi(n)/n-1|\le1/T$.
12. [Sparse chains in shorter intervals](notes/12-horizontal.md). Off the prime and dyadic families the upper density is $(1/2+o(1))/\log X$ on intervals of length at least $X^{2/3+\varepsilon}$, regardless of the span of the totients.
13. [A sharper dyadic reduction](notes/13-reduction.md). The unrestricted excess differs from the running dyadic excess by $O(N^{29/40})$.
14. [Exponential sums for short blocks](notes/14-short.md). Counting sums of two prime factors sharpens the short-block exponent to $74493/154900+\varepsilon$.
15. [Averaging prime pairs](notes/15-pairs.md). A criterion for a strict decrease in the second-order coefficient and an unconditional saving of $cN/\log^K N$ below the full dyadic count for some fixed $K>2$.
16. [Retaining all prime squares](notes/16-density.md). On a set of natural density one containing every prime square the excess is exactly the empty-window count. The deletion error improves to $O(N^{29/40})$.
17. [A subinterval test and 3030 terms near an endpoint](notes/17-interval.md). Lean checks the equivalence. A separate computation and published prime-gap data force at least 3030 terms in $((\sqrt x-1)^2,x]$ in a minimal positive block ending at $10^{10}\le x\le4\cdot10^{18}$.
18. [All integers through ten billion](notes/18-computation.md). All-prefix calculation, independent checks of selected statistics, and a larger effective family.
19. [Changes of factors in short blocks](notes/19-adjacent.md). An elementary bound $k\ll h x^{-1/8}$ by counting consecutive steps, and a separate [MathResearch 2.1 replay](formal/reduction-sequence-replay.json) of six logical results including the two implications from prime representatives to the goal. Existence of the representatives remains open.
20. [Long semiprime chains](notes/20-semiprimes.md). An order-of-magnitude theorem for semiprimes and a construction of large terminal clusters with negative weight. A uniform saving beyond $1/6$ is impossible for arbitrary short blocks.
21. [Counting shifts with an exponent pair](notes/21-shifts.md). A midpoint identity and a one-dimensional exponential sum give a short-block saving of $641/4380$ up to $\varepsilon$.
22. [Minimum width and a larger finite family](notes/22-width.md). A width constraint on every nonnegative block in a finite range, and a restricted equality through $4\cdot10^{18}$ that also permits products above $10^{10}$ of two primes with ratio at most $1.004$.
23. [Averaging the shifts after Poisson summation](notes/23-average.md). The local saving becomes $4/27$ up to $\varepsilon$, and the total positive weight of the short blocks in a single chain is $O_\varepsilon(N^{1139/2700+\varepsilon})$.
24. [A comparison model for the dyadic obstruction](notes/24-model.md). Two artificial sets have asymptotically matching counts for every specified admissible tuple but give bounded and unbounded running maxima respectively. This tests the information content of the estimates only.
25. [A larger dyadic cutoff by cumulative counting](notes/25-cutoff.md). Using the entry point of the last layer replaces $\log\log n$ by $2\log\log n$ in the numerator of Note 6. The transition for the full count can be located to smaller order.
26. [A logarithmic saving for odd integers](notes/26-logarithm.md). The error in the unrestricted reduction of Note 13 and the deletion bound of Note 16 both gain a factor $(\log N)^{\log 2/(2\log 3)}$.
27. [Common prime factors in short windows](notes/27-coprime.md). If $h<a$ and $h^2<12a$, the only possible noncoprime pair among numbers through $a+h$ with totients at least $a$ has the form $p^2,p(p+2)$. The Lean-checked classification is separate from the main goal. Fact 22 closes the semiprime classification in the main reduction.
28. [The contribution of equal totients](notes/28-ties.md). A formula for the difference between the weak and strict dyadic maxima, an estimate using prime pairs, and a comparison of the unrestricted maxima with error $O(G(N))$ from Note 26.

## Reproducible finite checks

[Scan program](checks/scan.cpp) · [All-prefix log](checks/ten-billion.txt) · [Comparison run](checks/scan-reference.txt) · [Independent totals](checks/audit.txt) · [Reproduction commands](notes/18-computation.md)

### Additional checks through twenty million

[Source](checks/check.cpp) · [First run](checks/result.txt) · [Extended run](checks/twenty-million.txt) · [Rational bounds](checks/constants.py)

~~~sh
c++ -std=c++17 -O2 checks/check.cpp -o check49
./check49 20000000
python3 checks/constants.py
python3 checks/protected.py
~~~

For every $2\le N\le 2\cdot 10^7$ the direct longest-increasing-subsequence calculation gives $f(N)=\pi(N)$. We also check the dyadic leaf formula against an independent strict subsequence calculation on the dyadic family. A prefix-maximum tree checks the local criterion by assigning each composite $n$ the score

$$
1+\max\big(\pi(\varphi(n)),\ \max_{m<n,\ m\ \mathrm{composite},\ \varphi(m)<\varphi(n)}\mathrm{score}(m)\big),
$$

with the inner maximum taken as zero if empty. This is the largest $\pi(\varphi(c_1))+k$ of a composite chain ending at $n$. The check requires it to be at most $\pi(n)$. The two endpoint calculations agree for every composite, with equality to $\pi(n)$ only at $4,9,25,121$ in this range. The algorithms share a totient sieve. These tests support implementation correctness only on the indicated finite range.

The [separate automatic certificate](formal/reduction-excluded.json) proves that no prime strictly between a selected integer's totient and that integer can occur in the same chain. Its [kernel replay](formal/reduction-excluded-replay.json) checks that fact alone. This disjointness does not assign distinct omitted primes to distinct composites.

The [MathResearch 2.2 bundle](formal/reduction-22.json) rechecks six certificates from 2.1 and adds four. Facts 14, 15 and 8 give a counting argument conditional on distinct prime representatives. Fact 17 handles a chain with exactly one nonprime $c$ provided that $(\varphi(c),c]$ contains a prime. The [strict replay](formal/reduction-22-replay.json) accepts all ten certificates and leaves the exact goal open. These formalizations overlap [Note 4](notes/04-exact.md). The missing step is to prove that the representatives always exist.

The precise upper-bound target is in [problem.json](problem.json). Primes attain the lower bound since $\varphi(p)=p-1$. A statement in Lean syntax by itself does not certify the theorem.

## Prior work and scope

- [Erdős Problems, entry 49](https://www.erdosproblems.com/49) contains several questions. [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/49.lean) distinguishes the exact variant.
- [Tao, *La Matematica* 3 (2024)](https://doi.org/10.1007/s44007-024-00115-z) proves the asymptotic statement even with ties allowed. Sections 2–4 introduce the ratio classes, the arithmetic decomposition and the obstacles from prime gaps and pairs. We build on those ideas.
- [Yi Yu, December 2026, preprint](https://zenodo.org/records/24706106) studies stabilization for restricted cofactors. See also the [aiXiv index](https://aixiv.online/problems/erdos-49). A restricted stabilization theorem permits a finite initial excess.
- [Public computation log](https://thsis.org/board/1167) reports equality through $4.2\cdot10^9$. Our separate scan covers that range and extends to ten billion. We have not audited the external code.

This is a targeted literature check through 2026-12-15 (China time). It cannot exclude unpublished work or establish novelty.

## Typesetting

With Tectonic, Python, ReportLab and pypdf, run from the repository root

~~~sh
tectonic paper/erdos49.tex
python3 paper/layout.py paper/erdos49.pdf output/pdf/erdos49.pdf
~~~

The paper covers Notes 1–4. Later results appear in the numbered research notes.
