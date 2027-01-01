# Reproducing the Lean checks

[Main results](../README.md) · [Exact statements](../Goldbach/Statements.lean) · [Audit report](audit.json) · [Run log](replay.txt)

The snapshot of 2 January 2027 was checked with Lean 4.36.0 on macOS arm64. The [manifest](../lake-manifest.json) pins Mathlib to [fc4f59e](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) and fixes the revisions of its dependencies. Our local Lake build used existing checkouts of these revisions via a package path map, with Lake's build cache fetching disabled. Mathlib build artifacts were already available. The machine-specific map is omitted.

## 1. Read the claims

[Statements.lean](../Goldbach/Statements.lean) imports Mathlib modules only. The three propositions use ordinary quantifiers, real cutoffs and explicit divisibility conditions. [Bridges.lean](../Goldbach/Bridges.lean) proves `integer_inverse_verified`, `rank_verified` and `gap_verified` using the internal theorems. All names below are in namespace `Goldbach`.

| Result | Checked conclusion | Limits |
|---|---|---|
| [Integer recovery](../Goldbach/IntegerInverse.lean) and [power cutoffs](../Goldbach/PowerInverse.lean) | `integer_inverse_of_gaps` under the finite test and `integer_inverse_at_power` for every fixed multiplicative interval and exponent strictly between zero and one. [The finite implication](../Goldbach/GapRecovery.lean) holds for coefficients in an additive commutative monoid. | The triangular coefficient bound, the exponent $20/19+\varepsilon$ and the count of zero columns are paper arguments. |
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
| Source rebuild | 44 local modules plus the import root |
| `#print axioms` | 384 theorems, 128 definitions and 4 structures. The union of dependencies is `propext`, `Classical.choice` and `Quot.sound`. |
| `leanchecker --fresh` | Passed replay using Lean's kernel |
| `leanexport` | 572,825,149 bytes, including dependencies of the 516 named declarations |
| Nanoda | 74,590 declarations checked |
| Con-ron and Con-leche | 71,991 declarations accepted by each in verified mode |
| `leanchecker --from-export` | Lean's default kernel accepted the export |

The export tools count dependencies and generated declarations differently. Both Con-ron and Con-leche report reconstructing a block of 30 generated records for `Lean.Syntax`. The checkers share parts of their design. These numbers count neither new mathematical results nor independent reviewers. The replay checks proof terms for the statements actually given. Relevance to the papers, originality and the unformalized arguments require mathematical review.
