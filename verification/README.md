# Reproducing the Lean checks

[Main results](../README.md) · [Exact statements](../Goldbach/Statements.lean) · [Audit report](audit.json) · [Run log](replay.txt)

The snapshot of 2 January 2027 was checked with Lean 4.36.0 on macOS arm64. The [manifest](../lake-manifest.json) pins Mathlib to [fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and fixes the revisions of its dependencies. Our local Lake build used existing checkouts of these revisions via a package path map, with Lake's build cache fetching disabled. Mathlib build artifacts were already available. The machine-specific map is omitted.

## 1. Read the claims

[Statements.lean](../Goldbach/Statements.lean) imports Mathlib modules only. The seven statements use ordinary quantifiers, real cutoffs and explicit divisibility conditions. [Bridges.lean](../Goldbach/Bridges.lean) proves the following results. All names are in namespace `Goldbach`.

| Statement | Proof | Additional analytic input |
|---|---|---|
| `integerInverseStatement` | `integer_inverse_verified` | None |
| `rankStatement` | `rank_verified` | None |
| `gapStatement` | `gap_verified` | None |
| `zeroColumnStatement` | `zero_column_verified` | None |
| `almostInverseStatement` | `almost_inverse_verified` | None |
| `shortIntervalRecoveryStatement` | `short_interval_recovery_verified` | `shortIntervalInput` |
| `shortIntervalRemovalStatement` | `short_interval_removal_verified` | `shortIntervalInput` |

For every $\delta>0$, `shortIntervalInput` asks for some $1/20<\theta<1/20+\delta$ such that all but $O(N/\log^2 N)$ integers $n$ in $(N,2N)$ have a prime in $[n,n+n^\theta]$. The estimate is taken from [Jia, p. 21](https://matwbn.icm.edu.pl/ksiazki/aa/aa76/aa7613.pdf#page=1) on paper. Lean checks the two implications from this proposition. No proof of Jia's theorem is included.

In both removal results the columns in the exceptional set are deleted from the matrix. The same set works for every coefficient. The ambient vector may be viewed as having zeros in those positions.

### Nine statements on critical columns and RH

[CriticalStatements.lean](../Goldbach/CriticalStatements.lean) also imports Mathlib alone. [CriticalBridges.lean](../Goldbach/CriticalBridges.lean) proves the first six statements and [VonKochBridges.lean](../Goldbach/VonKochBridges.lean) proves the last three.

| Statement | Proof | Interpretation |
|---|---|---|
| `criticalLawStatement` | `critical_law_verified` | The original range $\log X\le (C-1)Y$ |
| `uniformLawStatement` | `uniform_law_verified` | Square-root precision of the log count, exponential upper bound and strict emptiness test for all $X>0$ |
| `sparseDeficitStatement` | `sparse_deficit_verified` | Both directions between each sampled power bound and a lower bound on Chebyshev increments |
| `sparseRHStatement` | `sparse_RH_verified` | The full family of sparse bounds at any fixed ratio greater than one implies RH |
| `arithmeticEquivalenceStatement` | `arithmetic_equivalence_verified` | The integer test is equivalent to that family at ratio two |
| `arithmeticRHStatement` | `arithmetic_RH_verified` | The integer test implies RH |
| `vonKochPowerStatement` | `vonKoch_power_verified` | RH is equivalent to $\psi(x)-x=O_a(x^a)$ on $x\ge3$ for every fixed $1/2<a<1$ |
| `sparseIffRHStatement` | `sparse_iff_RH_verified` | For each fixed ratio greater than one the family of sparse bounds is equivalent to RH |
| `arithmeticIffRHStatement` | `arithmetic_iff_RH_verified` | The test with only natural numbers is equivalent to RH |

**Check the quantifiers.** The public theorem `Goldbach.arithmeticTest_iff_RiemannHypothesis` reads `Goldbach.arithmeticTest ↔ RiemannHypothesis`. Here `RiemannHypothesis` is Mathlib's proposition. No proof of either side by itself is used or supplied. The [Python computations](../experiments/critical/README.md), the mean-square estimate over moving endpoints, oscillations and limiting distributions are outside these Lean statements.

The [count proof](../Goldbach/CriticalCount.lean) combines a [cofactor sieve](../Goldbach/CriticalLower.lean) with [forced products](../Goldbach/CriticalUpper.lean) and a [prime-power correction](../Goldbach/PrimePowers.lean). For any positive $X$, [cost localization](../Goldbach/NearMinimum.lean) and a [separate injection](../Goldbach/FarDivisors.lean) handle near and distant multipliers. A [sampling result](../Goldbach/LatticeCost.lean) and [iteration](../Goldbach/ChebyshevLower.lean) yield a one-sided bound on $\psi$. The [zero exclusion](../Goldbach/ZeroFree.lean) uses a [disc comparison](../Goldbach/LandauDisc.lean), [positivity on the real ray](../Goldbach/PositiveMellin.lean) and the [Mellin integral](../Goldbach/ChebyshevWeight.lean).

In the direction from RH, [disc estimates](../Goldbach/ZeroStrip.lean) control the logarithmic derivative of the regularized zeta function. We [compute the Mellin transform](../Goldbach/PsiPrimitive.lean) of an integrated error, [invert and shift it](../Goldbach/PsiInversion.lean), and use [unit intervals](../Goldbach/PsiRecovery.lean) to recover the pointwise error. [Section 3.3](../papers/critical-columns.pdf#page=7) describes this proof. The sharper classical bound with $\sqrt{x}\log^2 x$ appears in a separate paper argument.

### One endpoint per index

The [three statements](../Goldbach/BinaryStatements.lean) import Mathlib alone. The base $B$ is fixed before the eventual threshold is chosen. The exponent in `integerMargin` is exactly five. Natural subtraction truncates the left argument at zero. The quotient at zero is one because $0^0=1$ in these definitions.

| Statement | Proof | Scope |
|---|---|---|
| `singleTestStatement` | [`single_test_verified`](../Goldbach/ColumnSwitch.lean) | RH is equivalent to eventual success at the left endpoint |
| `twoRangesStatement` | [`two_ranges_verified`](../Goldbach/ColumnSwitch.lean) | RH is equivalent to eventual success for all positive integers through the lower endpoint and failure for all integers from the upper endpoint |
| `finiteBinaryStatement` | [`finite_binary_verified`](../Goldbach/FiniteBinary.lean) | Both conclusions at every index from 2 through 21,701,388 in base two, without assuming RH |

In particular, the first statement has the form `∀ B, 2 ≤ B → ((∃ N, ∀ n ≥ N, …) ↔ RiemannHypothesis)`. The equivalence concerns an entire sequence. It does not attach to an individual integer. The proof derives a [four-logarithm error bound](../Goldbach/LogarithmicLoss.lean) under RH, controls the [future infimum](../Goldbach/EnvelopeLoss.lean) and compares it to the [integer margin](../Goldbach/IntegerMargin.lean).

The finite theorem uses an [explicit dyadic prime estimate](../Goldbach/DyadicTheta.lean) and two constructions of a zero column, [above a square-dependent threshold](../Goldbach/BarrierAtSquare.lean) and [for the initial indices](../Goldbach/BarrierAtSmall.lean). The same file as the finite theorem verifies failure at $n=1$, the first nonempty left cutoff among $n\ge2$ and the nonmonotonicity example at $X=35,39$. The [computer certificates for other bases](../experiments/critical/README.md) and the quantitative dependence of the threshold on the base are separate arguments.

### Joint divisor tests

[JointStatements.lean](../Goldbach/JointStatements.lean) imports only Mathlib. The finite results apply to one table at a time. In the first row of the table below each cutoff is strictly smaller than the corresponding entry in every pair. In the next three rows the finite support is arbitrary.

| Result | Files and theorem names |
|---|---|
| Cancellation of rows with exactly one prime and a certificate from a positive score | [`joint_reflection_verified`](../Goldbach/JointReflection.lean) |
| Exact mass reduction under nonconstant moment constraints | [`joint_moments_verified`](../Goldbach/JointDuality.lean), [positive extension](../Goldbach/PositiveMoments.lean) |
| Attainment of both extrema | [`joint_minimum_verified`](../Goldbach/JointMinimum.lean) |
| Penalty and upper bounds on replacement weights | [`bounded_moments` and `bounded_minimum`](../Goldbach/JointBounded.lean), [box constraints](../Goldbach/BoxMoments.lean) |
| Original ordered rows for $N=1978$ | [`primeCount1978` and `maskCount1978`](../Goldbach/JointInterval.lean) |
| One array with $1\le d,e\le7$ and normalization $c_{11}=1$ | [`seven_joint_optimum`](../Goldbach/JointSeven.lean) and [`seven_product_optimum`](../Goldbach/JointProduct.lean) |
| Additional floor on all rows | [`mixed_optimum`](../Goldbach/JointMixed.lean) |
| Finite penalty in place of both sign conditions | [`priced1978_optimum`](../Goldbach/JointPrice.lean) |

For the [asymptotic argument](../papers/joint-divisors.pdf), further files check the [effect of a lift](../Goldbach/JointLift.lean), [clipping estimates](../Goldbach/JointHeight.lean), [inversion](../Goldbach/JointInversion.lean), a [vector sieve inequality](../Goldbach/JointVector.lean), [two-component comparisons](../Goldbach/JointProbes.lean) and [absorption](../Goldbach/JointRobust.lean). The estimates for primes, actual counts of lifts, grid selection and the full asymptotic theorems remain paper arguments. The remaining 34 cases of the [experiment](../experiments/joint/README.md) have rational certificates in Python.

### How the proofs relate to the papers

| Result | Checked conclusion | Limits |
|---|---|---|
| [Integer recovery](../Goldbach/IntegerInverse.lean) and [power cutoffs](../Goldbach/PowerInverse.lean) | `integer_inverse_selected` works on a subfamily passing the [finite test](../Goldbach/GapRecovery.lean). The proof works in a quotient by the integer span of rows. `integer_inverse_at_power` uses the prime number theorem for every fixed power below one and above zero. | The triangular coefficient bound is on paper. |
| [Near-linear cutoff](../Goldbach/LogRecovery.lean) | [Dyadic exceptional sets](../Goldbach/ShortExceptions.lean) give a bound on the sum of $\log(p^+/p)$ over [large prime gaps](../Goldbach/PrimeGaps.lean). With the stated input this gives recovery up to $X/(\log X)^{20/19+\varepsilon}$. | The proof takes the forward short-interval estimate as a hypothesis. |
| [Removing columns](../Goldbach/GapTail.lean) | The [finite exponential moment](../Goldbach/PrimeMoment.lean) gives at most $D/Y^A$ deletions for any fixed $A>0$ and sufficiently large $Y=X/D$. With the stated input the bound is $D\exp(-Y^{19/20-\varepsilon}\log Y)$. | The intermediate estimate for a fixed $\theta$ uses $(\log C)/32$ in place of $(\log C)/16$. Both give the stated conclusion of Theorem 1. |
| [Zero columns](../Goldbach/ZeroColumns.lean) | With $D=X/(c\log X)$, [upper](../Goldbach/ZeroUpper.lean) and [lower](../Goldbach/ZeroLower.lean) bounds compare the count to $X^\beta$ on either side of the exponent $1-c(C-1)$. | The sharper error saving powers of the logarithm in [Theorem 2](../papers/prime-gaps-rank.pdf) remains on paper. The separate Lean law above gives error $o(\sqrt Y)$ for all $X>0$. No sharp cutoff for full rank is claimed. |
| [Recovery](../Goldbach/Recovery.lean) | `divisor_recovery` for every fixed exponent strictly between zero and one. `divisor_recovery_finite` takes an explicit supply of primes. | The bound close to the linear cutoff using Baker, Harman and Pintz is a paper proof. |
| [Extension](../Goldbach/Alphabet.lean) | `finite_range_extension_all` extends membership in a finite set of values to every positive integer. | Includes a support condition on the coefficients and the strict length restriction. |
| [Finite levels](../Goldbach/Levels.lean) | `finite_level_gap` and `finite_level_divergence` handle levels that may vary with the interval. | They give no numerical onset. The sharper asymptotic minimum is a paper result. |
| [Grid loss](../Goldbach/GridLoss.lean) and [bands](../Goldbach/AdaptiveBands.lean) | `grid_drop_from_bounds`, `band_partition_budget` and `band_cost_constant` check algebraic and finite summation steps of the quadratic bound. | The polynomial comparison, prime distribution and averaging steps remain on paper. |
| [Fixed real levels](../Goldbach/GridRigidity.lean) | `finite_grid_rigidity` for a prescribed finite set. | The uniform degree bound as the set moves is proved on paper. |
| [Signed transfer](../Goldbach/Colors.lean) and [mass](../Goldbach/Cost.lean) | The correlation identities, a sufficient excess and a support cost under explicit matching conditions. | The analytic construction of the color classes and the error estimates are separate. |
| [Three correlations](../Goldbach/Threshold.lean) | `prime_lower_of_majorants` and `pair_of_three` derive the bound and a criterion for existence. | A positive margin for every large even target is an unsolved input. |
| [Short polynomial weights](../Goldbach/Chebyshev.lean) and [calibration](../Goldbach/Calibration.lean) | Finite expansion, coefficient bounds and an estimate comparing two blocks. | `rawBlockPair_estimate` explicitly takes bounds on two mean errors. The distribution estimates are on paper. |
| [Coupling](../Goldbach/Coupling.lean) | `avoidCell_preserves` verifies a finite change in the joint law of two labels. | The construction over all blocks and its distribution estimates are on paper. |
| [Joint mean](../Goldbach/JointMean.lean) | `pairMean_eq_joint` and `pairMean_le_squarefree` for a finite set of primes. | The comparison with the infinite singular series and the extremal asymptotics are on paper. |

## 2. Build and audit

From the checkout root, with [Elan](https://github.com/leanprover/elan) and Python 3.10 or later available, run

```sh
lake exe cache get
lake --wfail build Goldbach
lake env python3 -B tools/verify.py
```

The [script](../tools/verify.py) builds every local source again in a new temporary directory, with warnings treated as errors and implicit variable creation disabled. It checks the import graph and scans the source according to this repository's naming conventions. This text scan is a safeguard with limited coverage. Lean elaboration, kernel replay and inspection of the statements provide separate checks.

## 3. Replay and compare

Using the tools supplied in the Lean 4.36.0 release, we ran the full check. It needs more time and temporary space than a regular build. See [Lean's description of the kernels](https://lean-lang.org/doc/reference/4.36.0/External-Kernels/) for their trust assumptions.

```sh
lake env python3 -B tools/verify.py --replay \
  --external nanoda con-ron con-leche leanchecker --report fresh.json
cmp fresh.json verification/audit.json
```

`fresh.json` contains the source SHA-256 digests, the declarations and their dependencies on axioms, the pins and the checks requested. The script only writes the report after the requested checks succeed. The log records the specific tool outputs. If a checker is unavailable on your platform, the build and the audit without that checker can still be run. An audit requesting different checks will have different metadata.

| Check | Recorded result |
|---|---|
| Source rebuild | 118 local modules plus the import root |
| `#print axioms` | 841 theorems, 267 definitions, 5 structures and 1 abbreviation. The union of dependencies is `propext`, `Classical.choice` and `Quot.sound`. |
| `leanchecker --fresh` | Passed replay using Lean's kernel |
| `leanexport` | 621,196,879 bytes, including dependencies of the 1,114 named declarations |
| Nanoda | 77,171 declarations checked |
| Con-ron and Con-leche | 74,554 declarations accepted by each in verified mode |
| `leanchecker --from-export` | Lean's default kernel accepted the export |

The export tools count dependencies and generated declarations differently. Both Con-ron and Con-leche report reconstructing a block of 30 generated records for `Lean.Syntax`. The checkers share parts of their design. These numbers count neither new mathematical results nor independent reviewers. The replay checks proof terms for the statements actually given. Relevance to the papers, originality and the unformalized arguments require mathematical review.
