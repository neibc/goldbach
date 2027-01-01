# Goldbach

[한국어](README.ko.md) · [Working papers](papers/README.md) · [Lean statements](Goldbach/Statements.lean) · [Verification](verification/README.md) · [Examples](experiments/README.md)

**The binary Goldbach conjecture remains open.** We study what can be learned about pairs of primes from divisor sums, and which information these sums lose. The main formal results concern recovery of coefficients and the cost of approximating primes. The analytic arguments are available as working papers for review.

## Recovering a coefficient from large integers

Suppose we can read only the values

$$
A(n)=\sum_{\substack{d\mid n\\d\le D}} a_d
\qquad (X<n\le C X).
$$

Both $n$ and $d$ are odd and squarefree. When $X=24$, $C=2$ and $D=5$, there are three coefficients. The rows $29,33,35$ give

$$
a_1=A(29),\qquad a_3=A(33)-A(29),\qquad a_5=A(35)-A(29).
$$

The same question makes sense for coefficients in any abelian group. Does the whole divisibility matrix $M_{n,d}=\mathbf{1}_{d\mid n}$ admit an integer left inverse?

* **Verified in Lean.** For every fixed $C>1$ and $0<\gamma<1$, the answer is yes for $D\le X^\gamma$ and all sufficiently large $X$. A [finite criterion](Goldbach/GapRecovery.lean) uses gaps between primes. The [integer argument](Goldbach/IntegerInverse.lean) applies the criterion in a quotient by the span of the rows.
* **On paper.** [Prime gaps and the rank of a divisibility matrix](papers/prime-gaps-rank.pdf) reaches $D\le X/(\log X)^{20/19+\varepsilon}$ for every fixed $\varepsilon>0$, using [Jia's theorem](https://matwbn.icm.edu.pl/ksiazki/aa/aa76/aa7613.pdf). For $C=2$ and $D=X/(c\log X)$ with fixed $0<c<1$, some columns are zero for all sufficiently large $X$. The exact boundary for recovery is open.

The [finite examples](experiments/rank/README.md) build integer combinations and check their product with $M$. They also exhibit failures for small $X$.

## What a short sum must pay for covering primes

Now take $C=2$, $D=X^\alpha$ with $0<\alpha<1/2$ and real coefficients. Let $0\le F\le1$ equal one at every prime in the interval. Assume

$$
\sum_n |F(n)-A(n)|=o(X/\log X),
$$

with the same odd squarefree restriction. Suppose $F$ takes at most $h$ values, where $h$ is fixed but the values may move with $X$. Then

$$
\frac{\log X}{X}\sum_{\substack{X<pq\le2X\\2<p<q\ \mathrm{prime}}}F(pq)
\longrightarrow\infty .
$$

[Theorem 2](papers/divisor-cost.pdf) gives a uniform separation from every such set of values when this mass stays bounded. [Lean checks the separation and the divergence](Goldbach/Levels.lean). The matching order of total mass as a function of $\alpha$, and the cost when the sum is exact, are studied in [separate paper arguments](papers/README.md).

## Where the prime-pair problem remains

For even $N$, the reflection $n\mapsto N-n$ preserves the interval $[1,N-1]$. It can carry a prime to a composite. [Composite colors](papers/composite-colors.pdf) transfers the weighted count of coprime prime pairs into a signed sum over composites. One sufficient step remains open. At **each** sufficiently large even $N$ we need the correlation of one composite class with itself to exceed its reference term by more than $3E$, where $E$ bounds the errors of the eight specified estimates. [Missing sums](papers/missing-sums.pdf) constructs a family of sets of composites satisfying the stated tests. The sumset of one member misses infinitely many even targets. This model gives no counterexample involving actual primes.

## Check the project

With [Elan](https://github.com/leanprover/elan) and Python 3.10 or later, run

```sh
lake exe cache get
lake --wfail build Goldbach
lake env python3 -B tools/verify.py
python3 -B tools/check_examples.py
```

[Three statements](Goldbach/Statements.lean) import only Mathlib. The [proofs](Goldbach/Bridges.lean) connect them to the implementation. The [verification guide](verification/README.md) describes kernel replay, external checks, exact pins and the limits of the checks.

OpenAI Codex assisted with proof search, literature review, writing, formalization and testing. This is an AI-assisted research release. Priority and independent expert review remain open. The [Korean research survey](docs/research.ko.md) compares recent results and public verification practices.
