# 4. The exact question as a count on one interval

Write $G$ for the statement that every strictly totient-increasing subset of $[1,N]$ has size at most $\pi(N)$ for every integer $N\ge2$.

**Equivalent statement.** For every $2\le a\le N$ and every strictly totient-increasing set $B$ of composite integers in $(a,N]$ with $\varphi(x)\ge a$ for $x\in B$,

$$
\#B\le\pi(N)-\pi(a).
$$

Both implications are proved in [Reduction.lean](../formal/Reduction.lean). Here is the argument.

- If $G$ holds, prepend the primes through $a$ to $B$. Their totients are at most $a-1$. Apply $G$ to the resulting set.
- Conversely, induct on $N$. The base case $N=2$ holds since $1$ and $2$ have equal totients. For prime $N>2$, discard $N$ if present and apply the bound at $N-1$. For composite $N>2$, take $a$ to be the largest selected prime, or $2$ if none occurs. Apply induction through $a<N$. All selected elements above $a$ are composite. Their totients are at least $a$ by strict increase when $a$ is selected. When no prime occurs, integers greater than $2$ have totient at least $2$. Thus the stated local bound applies to this suffix, giving $G$.

**A necessary consequence.** Take $N=p^2$, $a=\varphi(p^2)=p^2-p$ and $B=\{p^2\}$ for a prime $p$. The local inequality forces a prime in $(p^2-p,p^2)$ since $p^2$ is composite. This implication is the second theorem in the Lean file. It formalizes a known obstruction, cf. [Tao §4.1](https://arxiv.org/abs/2309.02325).

Checking singleton sets alone would leave longer composite chains untreated. The equivalence does not establish the local inequality. In particular the power-saving error from [Note 3](03-envelope.md) cannot be rounded away.

## The obstruction is sufficient for a restricted alphabet

With only $1$, primes and prime squares allowed, the assertion of exact maximality for every $N\ge2$ is **equivalent** to the prime-square window condition. The third Lean theorem verifies both directions.

Here is the finer counting identity behind it. Write $E_2(N)$ for the number of primes $p\le\sqrt N$ with no prime in $I_p=(p^2-p,p^2)$. Then the strict maximum on this alphabet is exactly

$$
\pi(N)+E_2(N).
$$

Replace $1$ by $2$ if needed. A chosen square $p^2$ rules out every prime in $I_p$, since a preceding prime $q$ needs $q-1<\varphi(p^2)=p^2-p$. The windows are disjoint as $(p+1)^2-(p+1)>p^2$. So selecting a square with nonempty window costs at least one distinct prime. All empty-window squares can be selected together with all primes, since the squares have increasing totients and every earlier prime is compatible. This proves the identity. Only the equivalence, not this more detailed identity, is formalized.

The Lean proof of sufficiency uses a direct injection. Send each prime to itself, $1$ to $2$, and a selected prime square to a prime from its window. If two squares $p^2<q^2$ occur, then $p^2\le q(q-1)$. The same ordering of representatives follows for mixed pairs from strict increase of totients. This is where allowing general composites would need a new argument.

## Matching the original maximum

The fourth Lean theorem expands the definition of the strict maximum used in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/49.lean). The supremum is over the cardinalities of all admissible finite sets. Their sizes are bounded by the interval cardinality, and the cardinality of the primes through $N$ belongs to the set. These two facts show that the universal upper bound in this project is equivalent to the assertion that the supremum equals $\pi(N)$ for every $N\ge2$. The proof imports no conjecture or admitted theorem from that repository.

## An equivalent assignment of distinct primes

For each strict chain $A$, consider the requirement that there be an injection $g$ on its terms, taking prime values with

$$
\varphi(x)<g(x)\le\max(x,2) \qquad (x\in A).
$$

The maximum with $2$ accommodates $x=1$. This requirement for every chain is equivalent to $G$. One implication is immediate by counting the available primes for a chain through any $N\ge2$.

For the other direction assume $G$. Number the primes from one. For each $x\in A$ set

$$
r(x)=\max_{\substack{z\in A\\z\le x}}
\big(\pi(\varphi(z))+\#(A\cap[z,x])\big).
$$

Taking $z=x$ shows $r(x)>\pi(\varphi(x))$. For $x<y$ in $A$, a witness attaining the maximum at $x$ gains at least the term $y$ when the right endpoint becomes $y$. Thus the ranks strictly increase.

To bound the ranks from above, prepend all primes through $\varphi(z)$ to $A\cap[z,x]$. These primes are below $z$ and their totients are less than $\varphi(z)$, including the vacuous case $z=1$. The new chain lies below or at $\max(x,2)$. Hence $G$ bounds every candidate rank by $\pi(\max(x,2))$. Taking $g(x)$ to be the prime of rank $r(x)$ gives the desired injection. In fact this choice preserves order. The Lean file checks both implications separately.

The rank formula points to the missing inequality. Without assuming $G$, the same ranks still increase and exceed their lower limits. Proving the upper limits simultaneously for every chain would solve the problem. Using $G$ to prove them only establishes the equivalence.

The additional checked declarations cover the implication from a sequence-indexed composite-block estimate, the bound on the number of selected primes preceding a nonprime, and the necessity of a prime in $(\varphi(c),c)$ for every composite $c$. The last statement assumes $G$. None of these proofs supplies the required primes for arbitrary $c$.

## Verification

The checked file imports two Mathlib modules and Lean. From the repository root, with Lean and Lake installed, run

~~~sh
cd formal
lake update
lake exe cache get
lake env lean Reduction.lean
~~~

We used Lean 4.36.0 and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` from a prebuilt dependency tree. The nine declarations use only the standard axioms of propositional extensionality, classical choice and quotient soundness. Their proof terms were also checked using the MathResearch 2.0 verifier and replayed from the [certificate bundle](../formal/reduction-certificate.json). Its [replay result](../formal/reduction-replay.json) explicitly leaves the main goal unproved. The analytic estimates in Notes 1–3 and 5–9 are written arguments.
