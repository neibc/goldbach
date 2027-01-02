# Goldbach

[한국어](README.ko.md) · [Working papers](papers/README.md) · [Lean statements](Goldbach/Statements.lean) · [Critical counts](Goldbach/CriticalStatements.lean) · [Verification](verification/README.md) · [Examples](experiments/README.md)

**The binary Goldbach conjecture remains open.** We study what can be learned about pairs of primes from divisor sums, and which information these sums lose. The formal results concern recovery of coefficients, counts of zero columns and the cost of approximating primes. The analytic arguments are available as working papers for review.

## What is the best score at 1978?

Take $x+y=1978$ and $660\le x\le1318$. Keep ordered pairs of coprime odd squarefree integers. There are 202 pairs, including **20 prime pairs**. How high can a divisor test score on this interval? For the whole interval choose one real table $c$ with $c_{11}=1$ and set

$$
P(x,y)=\sum_{\substack{d\mid x,\ e\mid y\\1\le d,e\le7}}c_{de}.
$$

Sum $P(x,1)$ when $y$ is prime, add $P(1,y)$ when $x$ is prime and subtract $P(x,y)$ on all rows. A prime pair contributes one. A pair with exactly one prime contributes zero. For a lower bound it suffices to require $P\ge0$ when both entries are composite.

| One fixed table | Maximum score |
|---|---:|
| A product of two divisor sums, with different factors allowed | 0 |
| An arbitrary joint table | 3 |
| A joint table with the additional floor $P\ge-s$ on all pairs, $s\ge0$ | $\min(3,6s)$ |

A score of 3 implies at least four prime pairs here because reversal has no fixed points. The exhibited optimal table has negative values on just two ordered pairs. They are $(823,1155)$ and its reverse. [Lean proofs](verification/README.md#joint-divisor-tests) cover all real coefficients and the [penalty variant](Goldbach/JointPrice.lean). The [independent calculation](experiments/joint/README.md) includes 35 selected cases.

For example, keep $N/3\le x\le 2N/3$ and increase the divisor limits on both sides to $N^{1/7}$. For even $N$ tending to infinity the [paper](papers/joint-divisors.pdf) gives the same leading term for the two optima, $-168\,\mathfrak S(N)(N/3)/\log^2 N$, where $\mathfrak S(N)>0$ is the Goldbach singular series. In this range even the best such score is eventually negative. The asymptotic comparison is a paper argument.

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

[Prime gaps and the rank of a divisibility matrix](papers/prime-gaps-rank.pdf) gives three answers. Fix $C>1$ and set $Y=X/D$ for $1\le D\le X$.

* **Full recovery.** [Lean verifies](Goldbach/PowerInverse.lean) recovery for $D\le X^\gamma$ with any fixed $0<\gamma<1$ and all sufficiently large $X$. For each fixed $\varepsilon>0$, the paper reaches $D\le X/(\log X)^{20/19+\varepsilon}$. [Lean verifies the implication](Goldbach/LogRecovery.lean) from an explicit estimate for primes in almost all short intervals. [Jia's theorem, p. 21](https://matwbn.icm.edu.pl/ksiazki/aa/aa76/aa7613.pdf#page=1) supplies this estimate on paper.
* **Recovery after deleting columns.** For any fixed $A>0$, once $Y$ is sufficiently large we can delete at most $D/Y^A$ columns and find an integer left inverse for the remaining matrix. With the short-interval estimate the bound improves to $D\exp(-Y^{19/20-\varepsilon}\log Y)$ for small fixed $\varepsilon>0$. [Both versions are formalized](Goldbach/GapTail.lean). A single set is deleted for all recovered coefficients.
* **Zero columns.** At $D=X/(c\log X)$ with fixed $c>0$, write $\nu=1-c(C-1)$. [Lean verifies](Goldbach/Bridges.lean) that for $\nu>0$ the number of zero columns is $X^{\nu+o(1)}$, and for $\nu<0$ it is eventually zero. At $\nu=0$ the formal upper bound is $<X^\beta$ for each fixed $\beta>0$ once $X$ is large enough. The sharper estimate of Theorem 2 is on paper.

The exact boundary for full recovery remains open. For example, at $X=10$, $C=2$, $D=5$ every column is nonzero, yet the columns for $3$ and $5$ coincide. Both occur only in row $15$.

The [finite examples](experiments/rank/README.md) build integer combinations and check their product with $M$. They also exhibit failures for small $X$.

## What happens at the boundary?

[Zero columns of divisibility matrices and the zeros of zeta](papers/critical-columns.pdf) studies $D=X/Y$. Write $N$ for the number of columns that vanish on every row and $\psi(x)=\sum_{p^j\le x}\log p$ over prime powers. Uniformly for all $X>0$ as $Y$ grows with $C>1$ fixed, [Lean proves](Goldbach/CriticalCount.lean)

$$
\log(1+N)=\left(\log X-\inf_{u\ge Y}\{\psi(Cu)-\psi(u)\}-\sqrt Y\right)_+ +o(\sqrt Y).
$$

A separate upper bound detects exact absence. The subtraction of $\sqrt Y$ accounts for the cost of blocking products of two primes after including prime powers in $\psi$. For [distant multipliers](Goldbach/FarDivisors.lean), the exponent of two in an auxiliary integer identifies the multiplier interval. Its odd part recovers the cofactor. This gives an upper bound independent of the number of intervals.

**An integer test.** Set $C=2$, $m=n^2$, $Y=m$ and $X=\lfloor(m+1)^{m^2}/m^{m^2}\rfloor$. The paper relates the Riemann hypothesis (RH) to the following condition on the resulting count $N_n$.

> For each integer $k\ge1$, at every sufficiently large index $n$ there is an integer $a\ge0$ with $1+N_n\le2^a$ and $a^k\le n^{k+1}$.

**Lean verifies both directions.** The theorem [`arithmeticTest_iff_RiemannHypothesis`](Goldbach/VonKochBridges.lean) identifies this [integer condition](Goldbach/CriticalStatements.lean) with Mathlib's `RiemannHypothesis`. Neither proposition is proved separately here. The [first direction](Goldbach/CriticalBridges.lean) passes through a family of bounds with $X=2^{n^2}$ and $Y=\log X$. For the converse we [derive](Goldbach/PsiRecovery.lean) $\lvert\psi(x)-x\rvert\le K_b x^b$ for every fixed $1/2<b<1$ and $x\ge3$ under RH. Section 3.3 of the paper follows the Lean argument. The oscillation and distribution results remain on paper.

[Finite certificates](experiments/critical/README.md) show $N_{243}=N_{245}=0$, while $N_{244}\ge787{,}395$ and $N_{733}>2^{158}$. These last two bounds count explicit families of columns.

### One endpoint at each index

Can we ask only whether every column is nonzero? Fix a base $g\ge2$, let $\ell$ be the number of digits of $n$ in that base, and put

$$
h=n\ell^5,\quad A(q)=\left\lfloor(1+1/q)^{q^2}\right\rfloor,\quad A(0)=1,\quad L=A(\max(n^2-h,0)),\quad R=A(n^2+h).
$$

For $Y=n^2$, write $W(X)$ when **every** odd squarefree $a\le X/Y$ has an odd squarefree multiple in $(X,2X]$. [Lean verifies](Goldbach/ColumnSwitch.lean) that each of the following [integer tests](Goldbach/BinaryStatements.lean) is equivalent to RH, for each fixed base.

* At every sufficiently large $n$, $W(L)$ holds.
* At every sufficiently large $n$, $W(X)$ holds for all integers $1\le X\le L$ and fails for all integers $X\ge R$.

No monotonicity is assumed. At $Y=4$ the column for 7 vanishes at $X=35$ and all columns are hit at $X=39$. The [moving line argument](Goldbach/LogarithmicLoss.lean) gives the conditional error $O(\sqrt{x}\log^4 x)$ for $\psi(x)$ used in the forward direction.

[The base-two proof](Goldbach/FiniteBinary.lean) covers both ranges for **every $2\le n\le21{,}701{,}388$** without assuming RH. For $2\le n\le6{,}436{,}343$, the left range contains no eligible columns. The first nonempty cutoff occurs at $n=6{,}436{,}344$ among indices $n\ge2$. At $n=1$ the left test fails. These indices refer to a divisibility matrix. They do not measure a range of even integers checked for Goldbach. The [other bases](experiments/critical/README.md) have separate arithmetic certificates. At $n=733,999$ we also [locate the first disappearance and return](experiments/critical/first.py) exactly.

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

[The first seven statements](Goldbach/Statements.lean) import only Mathlib. Two take the short-interval estimate as a hypothesis. The [proofs](Goldbach/Bridges.lean) connect them to the implementation. [Nine additional statements](Goldbach/CriticalStatements.lean) address the boundary case. [Three more statements](Goldbach/BinaryStatements.lean) use only the presence or absence of zero columns. The [verification guide](verification/README.md) describes kernel replay, external checks, exact pins and the limits of the checks.

OpenAI Codex assisted with proof search, literature review, writing, formalization and testing. This is an AI-assisted research release. Priority and independent expert review remain open. The [Korean research survey](docs/research.ko.md) compares recent results and public verification practices.
