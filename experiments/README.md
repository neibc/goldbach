# Finite examples

From the project root, run all twelve programs with Python 3.10 or later. Only the standard library is needed.

```sh
python3 -B tools/check_examples.py
```

The runner executes each file with the same Python interpreter. Ten outputs are compared to their accompanying JSON files. The grid example compares its two profiles to the embedded paper table. A separate verifier replays all 35 divisor certificates using exact rational arithmetic.

| Question | Calculation | Evidence |
|---|---|---|
| What can a table prove at 1978? | [Full interval](joint/interval.py) | [Counts, costs and weights at both penalty endpoints](joint/interval.json) |
| When does a joint array beat a product? | [Rational optima](joint/README.md) | [35 certificates](joint/certificates.json) with [generator](joint/solve.py) and [verifier](joint/verify.py) |
| Can we actually form the row combinations? | [Integer inverses](rank/inverse.py) | [Ten products on the retained columns](rank/inverse.json) checked against the integer identity matrix, including one with all 6,931 columns. Seven tests retain every column |
| How does recovery fail? | [Rank tests](rank/README.md) | [Rational dependencies, rank modulo two and zero columns](rank/rank.json) |
| How can a column survive when every eligible prime multiplier is blocked? | [Two tests of the support and a rational moment calculation](rank/obstructions.py) | [107,540 columns and 2,304 moment tests](rank/obstructions.json) |
| Can adjacent integer windows behave differently? | [Critical columns](critical/README.md) | [Exact emptiness at 243 and 245, at least 787,395 zero columns at 244](critical/columns.json) |
| Does the yes-or-no test survive a change of base? | [Integer endpoints and both ranges](critical/switch.py) | [Eleven checks and a failure at 999 in all bases from 1,000 up](critical/switch.json) |
| Where does the very first column disappear and reappear? | [Exact intervals](critical/first.py) | [Integer products at 733 and 999](critical/first.json) |
| How much room is there in the quadratic estimate? | [Interpolation and endpoint arithmetic](constants/README.md) | [Rational certificates for 927 grid cases](constants/bounds.json) |
| Does rounding preserve the conditional calculation? | [Ordered pairs and overlapping tests](rounding/README.md) | [Exhaustive comparisons on small blocks](rounding/rounding.json) |
| How do four real levels affect a degree threshold? | [Grid profiles](grid-profile/README.md) | [Exhaustive finite differences and interpolation](grid-profile/profiles.py) |

The experiments check these finite inputs. Uniformity in the interval, degree or coefficient list requires the corresponding [paper](../papers/README.md) or [formal proof](../verification/README.md).
