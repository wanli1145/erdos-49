# Erdős 49 · Strictly increasing totients

For $N\ge 2$, let $f(N)$ be the largest size of a subset of $\{1,\ldots,N\}$ on which Euler's totient is strictly increasing in the usual order. Is $f(N)=\pi(N)$ for **every** $N\ge 2$?

**Status — partial results.** This repository records an AI-assisted research investigation initiated by wanli1145. The proofs here are working mathematical arguments produced and checked with AI assistance. They have no peer review. No priority or solution of the exact conjecture is claimed.

## Main estimate

The working proof below gives the unrestricted strict bound

$$
0\le f(N)-\pi(N)\le (2\log 2+o(1))\frac{N}{\log^2 N}.
$$

More precisely, if $L(b)$ is the strict maximum restricted to numbers $2^j p$ with $j\ge 1$ and $p$ an odd prime, the excess differs from $\max_{0\le b\le N}(L(b)-\pi(b))$ by $O(N^{1-10^{-5}})$. The proof gives an explicit formula for $L$ in terms of primes in dyadic intervals. The error can still contain a counterexample.

## Research notes

1. [Concentration on a single large prime factor](notes/01-concentration.md). A uniform elementary lattice estimate for two large prime factors, including factors of similar size. It applies even to nondecreasing totient chains.
2. [Local density away from two slopes](notes/02-local.md). Separates prime and dyadic terms from a sparser remainder.
3. [The reduction and second-order bound](notes/03-envelope.md). Counts disjoint dyadic intervals and uses the last selected dyadic term to compare the entire strict chain with the primes.
4. [The exact local criterion](notes/04-exact.md). Lean checks the equivalence with the original upper bound and the necessary prime-square condition. The analytic estimates have no Lean certificate.

The precise upper-bound target is in [problem.json](problem.json). Primes attain the lower bound since $\varphi(p)=p-1$. A statement in Lean syntax by itself does not certify the theorem.

## Prior work and scope

- [Erdős Problems, entry 49](https://www.erdosproblems.com/49) contains several questions. [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/49.lean) distinguishes the exact variant.
- [Tao, *La Matematica* 3 (2024)](https://doi.org/10.1007/s44007-024-00115-z) proves the asymptotic statement even with ties allowed. Sections 2–4 introduce the ratio classes, the arithmetic decomposition and the obstacles from prime gaps and pairs. We build on those ideas.
- [Yi Yu, December 2026, preprint](https://zenodo.org/records/24706106) studies stabilization for restricted cofactors. See also the [aiXiv index](https://aixiv.online/problems/erdos-49). A restricted stabilization theorem permits a finite initial excess.
- [Public computation log](https://thsis.org/board/1167) reports equality through $4.2\cdot10^9$. This is an external report which we have not independently reproduced.

This is a targeted literature check through 2026-12-15 (China time). It cannot exclude unpublished work or establish novelty.
