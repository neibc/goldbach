# Working papers

[Project](../README.md) · [검토 안내](../README.ko.md) · [Verification by result](../verification/README.md) · [Finite examples](../experiments/README.md)

For the zero count at the critical cutoff see **Zero columns of divisibility matrices and the zeros of zeta**, Theorem 1. Corollary 3 gives the [arithmetic test](../Goldbach/CriticalStatements.lean). Corollary 3A asks [one yes-or-no question](../Goldbach/BinaryStatements.lean) per index. For recovery, read **Prime gaps and the rank of a divisibility matrix**, Section 2, together with [the seven formal statements](../Goldbach/Statements.lean). For the original question about adding primes, start with **Composite colors**, Section 1, and **Missing sums**, Theorem 1.

These AI-assisted papers are open for review. A Lean reference below identifies a specific result or component. The wider analytic arguments have not been formally verified in full. No paper claims a proof of binary Goldbach.

## Recovery and the cost of prime weights

Throughout this group, the observation set consists of odd squarefree integers. A sum of length $D$ uses one list of coefficients at divisors $d\le D$. For $(X,2X]$ we normalize masses and sums of absolute errors by multiplying by $(\log X)/X$. In these cost questions $0<\alpha<1/2$ is fixed.

### 1. [Prime gaps and the rank of a divisibility matrix](prime-gaps-rank.pdf) · [TeX](prime-gaps-rank.tex)

Theorem 3 gives a finite test for integer left inversion on $(X,\rho X]$. A product of prime ratios measures how much space is needed to replace large prime factors. Theorem 1 uses a theorem on almost all short intervals to reach $D\le X/(\log X)^{20/19+\varepsilon}$. Theorem 2 counts zero columns. Section 5 of revision 2 explains which results are formalized. [Lean](../Goldbach/PowerInverse.lean) proves full recovery at each fixed power $0<\gamma<1$ for fixed $\rho>1$, [a first-order zero-column count](../Goldbach/Bridges.lean) and [recovery after deleting at most $D/(X/D)^A$ columns](../Goldbach/GapTail.lean) for arbitrary fixed $A>0$ and sufficiently large $X/D$. Both conclusions of Theorem 1 follow in Lean from [one stated hypothesis](../Goldbach/Statements.lean) supplied on paper by Jia. The [executable examples](../experiments/rank/README.md) check actual integer inverses.

### 2. [Zero columns of divisibility matrices and the zeros of zeta](critical-columns.pdf) · [TeX](critical-columns.tex)

Theorem 1 gives the square-root correction to the least cost over future multiplier intervals. The estimate is uniform for all positive $X$, using an [injection for odd cofactors](../Goldbach/OddCofactor.lean). Theorem 2 relates samples at $X=2^{n^2}$ to one-sided Chebyshev bounds. Corollary 3 uses only integers. Lean verifies [the count and the reduction to a one-sided error bound](../Goldbach/CriticalBridges.lean) and [both directions of the sparse and integer RH criteria](../Goldbach/VonKochBridges.lean). Revision 4 explains the Mellin inversion proof in Section 3.3 and gives [two further equivalences](../Goldbach/ColumnSwitch.lean) in Corollary 3A. The [first](../Goldbach/BinaryStatements.lean) asks only whether every column is hit at one endpoint per index. Section 3.7 [proves both ranges in base two](../Goldbach/FiniteBinary.lean) unconditionally for $2\le n\le21{,}701{,}388$. Theorems 4 and 5 on extremes, cumulative growth and limiting distributions are on paper. [Finite checks](../experiments/critical/README.md) give exact emptiness at $243$ and $245$, with at least $787{,}395$ zero columns at $244$ in the integer test. Section 3.8 [locates the first disappearance and return](../experiments/critical/first.py) for $n=733$ and $n=999$.

### 3. [Exact divisor sums on a dyadic interval](exact-covers.pdf) · [TeX](exact-covers.tex)

Consider a sum with values in $[0,1]$, equal to one at primes and taking at most $h$ distinct values for fixed $h\ge2$. If $D=X^\alpha$ and $h\alpha<1$, its least normalized mass on products of two distinct primes is
$\log L-\log\log L-\log\sigma+o(1)$, where $L=\log X$ and $\sigma$ is the degree versus sensitivity exponent for Boolean functions. The value of $\sigma$ remains open. [Lean](../Goldbach/Recovery.lean) verifies Theorem 2 and [extension of the range constraint](../Goldbach/Alphabet.lean).

### 4. [The cost of bounded divisor sums that equal one on primes](divisor-cost.pdf) · [TeX](divisor-cost.tex)

For a weight $0\le F\le1$ equal to one at primes and approximated by one divisor sum of length $X^\alpha$ with normalized absolute error tending to zero, Theorem 1 gives the lower bound $\max(2/\alpha,1/(7\alpha^2))$ on limiting inferior normalized mass. Exact examples attain the order $\alpha^{-2}$. With a fixed number of levels even the mass on semiprimes diverges. [Theorem 2 in Lean](../Goldbach/Levels.lean) includes a uniform version for moving real levels. [Finite checks](../experiments/constants/README.md) test constants used in Section 3.

### 5. [Polynomials taking few values on consecutive integers](few-values.pdf) · [TeX](few-values.tex)

For a nonconstant real polynomial with at most $h$ values on $\{0,\ldots,n\}$, the degree is at least $n-(1+o(1))h\log h\,n/\log n$ when $h\log h=o(\log n)$. The locations of the values are unrestricted. The [formal lemma](../Goldbach/GridRigidity.lean) treats a fixed finite set. A [finite calculation](../experiments/grid-profile/README.md) illustrates how the locations affect the threshold.

### 6. [Divisor sums at the critical length and beyond](critical-range.pdf) · [TeX](critical-range.tex)

For fixed $h\ge3$ at $h\alpha=1$ the exact minimum of the normalized semiprime mass is bounded between $\log L-\log\log L-\log(1+\sigma)+o(1)$ and $\log L-\log\log L-\log\sigma+o(1)$. The paper studies error budgets and the part of the mass saved above a fixed power. For sums of length $X$ a coefficient estimate reaches indices $d\le 2X/3$ whose prime factors all exceed $C(L/\log L)^{40/19}$. Without a restriction on prime factors, zero columns already occur below $2X/3$ by paper 1.

## Reflection in a fixed even integer

For a fixed even $N$, let $\mathcal C_I(f,g)$ sum $f(n)g(N-n)$ over integers $n\in I\subseteq[1,N-1]$ with $\gcd(n,N)=1$. Write $\theta(p)=\log p$ on primes and $\theta(n)=0$ otherwise. For pointwise upper bounds $S,T$ for $\theta$ on the two sides,

$$
\mathcal C_I(S,\theta)+\mathcal C_I(\theta,T)-\mathcal C_I(S,T)
=\mathcal C_I(\theta,\theta)-\mathcal C_I(S-\theta,T-\theta).
$$

This identity gives a lower bound for the prime-pair count with logarithmic weights. The sign of the lower bound is crucial.

### 7. [Composite colors for the binary Goldbach correlation](composite-colors.pdf) · [TeX](composite-colors.tex)

Disjoint classes of squarefree composites give a signed correlation that reproduces the prime correlation up to errors smaller than any fixed negative power of $\log N$ times $N$. This includes an unweighted version. [Lean](../Goldbach/Colors.lean) checks the transfer under explicit estimates. The [rounding calculation](../experiments/rounding/README.md) illustrates the paper's deterministic selection on small blocks.

### 8. [Prime distribution tests and missing even sums](missing-sums.pdf) · [TeX](missing-sums.tex)

A family of disjoint sets of odd squarefree composites satisfies the stated distribution and reflection estimates. Its distinguished set $\mathcal P$ has a sumset missing every sufficiently large member of the sequence $2^{3^j}$. The reflected weights in Theorem 1, part 4, are $D_i,D,T$. The weight $P$ of the distinguished set is among the inputs on the other side. [The finite coupling](../Goldbach/Coupling.lean) preserves the marginals while suppressing one joint outcome. The global construction is a paper proof.

### 9. [Two short divisor sums on a fixed additive reflection](paired-cost.pdf) · [TeX](paired-cost.tex)

Papers 9–11 take $J=N-I$, with interval length at least $N/(\log N)^D$ for fixed $D>0$. On each side a single list of coefficients defines an exact divisor sum, supported after restriction to odd squarefree inputs and equal to one on odd primes in that interval. The lists may depend on $N,I$ and have lengths at most $N^a,N^b$ for fixed $0<a,b<1/2$. Each sum is multiplied by the logarithm. In paper 9 both sums take values in $[0,1]$ before multiplication. The three-term lower bound is then negative for all sufficiently large even $N$. The [formal criterion](../Goldbach/Threshold.lean) spells out the margin a more general pair of majorants would need.

### 10. [The optimal three-term bound from two nonnegative divisor sums](extremal-pairs.pdf) · [TeX](extremal-pairs.tex)

Removing the upper cap of one changes the optimization problem. The central case requires both $\liminf\log(\inf I)/\log N\ge a/3$ and $\liminf\log(\inf J)/\log N\ge b/3$. Then the optimal lower bound divided by the interval length times the singular series is $2/a+2/b-4/(ab)+o(1)$. On the full interval the leading term in the same normalization is $-4(\log\log N)^2/(ab)$. The [joint local mean](../Goldbach/JointMean.lean) is checked for finite prime sets. The extremal estimates are paper proofs.

### 11. [Bounds for divisor sums at intermediate endpoints](endpoint-bounds.pdf) · [TeX](endpoint-bounds.tex)

If the first endpoint is $N^{\delta+o(1)}$ with $0<\delta<a/3$, the paper bounds the cost from both sides. Each of $I,J$ must separately have a central, intermediate or small endpoint, with its own exponent. For a small endpoint $\log(\inf I)=o(\log N)$ or the corresponding condition on $J$. The gap between the two first-side cost coefficients is less than $0.108/a$. The construction and the obstruction use different tests of the prime factors. The exact optimum in this range remains open.

### 12. [Joint divisor tests for the binary Goldbach problem](joint-divisors.pdf) · [TeX](joint-divisors.tex)

Here one table may depend on both divisors. Only the values on actual pairs of two composites must be nonnegative. Section 2 gives a [fully checked example](../verification/README.md#joint-divisor-tests) where this freedom improves the best score from 0 to 3. It also solves two variants with an extra floor or a penalty.

For even $N$, use ordered coprime odd squarefree pairs $x+y=N$ with $x$ in a central interval of length $H\ge N/(\log N)^D$. Theorem 1 gives the sharp main term of the best lower bound in the stated ranges of cutoffs $N^a,N^b$ and partitions. In units of $\mathfrak S(N)H/\log^2 N$ it is $2/a+2/b-4/(ab)$, attained to leading order by a product. Examples include $a=b=1/7$ for one table and $a=b=1/26$ for up to $N^{3/4}$ tables. Theorem 2 allows omissions and penalized negative values. The analytic proofs are open to review.

## Typesetting

The sources are self-contained LaTeX files with inline bibliographies. Each PDF can be built separately from this directory. For example,

```sh
tectonic --untrusted prime-gaps-rank.tex
```

The first build may download TeX resources. The release PDFs were compiled with cached resources.
