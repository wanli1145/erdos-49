# Erdős 49 · Strictly increasing totients

For $N\ge 2$, let $f(N)$ be the largest size of a subset of $\{1,\ldots,N\}$ on which Euler's totient is strictly increasing in the usual order. Is $f(N)=\pi(N)$ for **every** $N\ge 2$?

**Status — partial results.** This repository records an AI-assisted research investigation initiated by wanli1145. The proofs here are working mathematical arguments produced and checked with AI assistance. They have no peer review. No priority or solution of the exact conjecture is claimed.

## Research notes

1. [Concentration on a single large prime factor](notes/01-concentration.md). A uniform elementary lattice estimate for two large prime factors, including factors of similar size. It applies even to nondecreasing totient chains.

The precise upper-bound target is in [problem.json](problem.json). Primes attain the lower bound since $\varphi(p)=p-1$. A statement in Lean syntax by itself does not certify the theorem.

## Prior work and scope

- [Erdős Problems, entry 49](https://www.erdosproblems.com/49) contains several questions. [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/49.lean) distinguishes the exact variant.
- [Tao, *La Matematica* 3 (2024)](https://doi.org/10.1007/s44007-024-00115-z) proves the asymptotic statement even with ties allowed. Sections 2–4 introduce the ratio classes, the arithmetic decomposition and the obstacles from prime gaps and pairs. We build on those ideas.
- [Yi Yu, December 2026, preprint](https://zenodo.org/records/24706106) studies stabilization for restricted cofactors. See also the [aiXiv index](https://aixiv.online/problems/erdos-49). A restricted stabilization theorem permits a finite initial excess.
- [Public computation log](https://thsis.org/board/1167) reports equality through $4.2\cdot10^9$. This is an external report which we have not independently reproduced.

This is a targeted literature check through 2026-12-15 (China time). It cannot exclude unpublished work or establish novelty.
