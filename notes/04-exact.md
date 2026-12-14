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

## Verification

The checked file imports two Mathlib modules and Lean. From the repository root, with Lean and Lake installed, run

~~~sh
cd formal
lake update
lake exe cache get
lake env lean Reduction.lean
~~~

We used Lean 4.36.0 and Mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` from a prebuilt dependency tree. The two declarations use only the standard axioms of propositional extensionality, classical choice and quotient soundness. Their proof terms were also checked using the MathResearch 2.0 verifier and replayed from the [certificate bundle](../formal/reduction-certificate.json). Its [replay result](../formal/reduction-replay.json) explicitly leaves the main goal unproved. The analytic estimates in Notes 1–3 are written arguments.
