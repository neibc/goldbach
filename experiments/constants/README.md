# Checking the grid estimate and the numerical margin

The lower bound in [The cost of bounded divisor sums](../../papers/divisor-cost.pdf), Section 3, uses two numerical factors. The small-prime selection retains at least $0.511$ up to a vanishing error. The completion step uses $0.56$. Their product divided by two is $3577/25000$, exceeding $1/7$ by $39/175000$.

Run from this folder with Python 3.10 or later. Only the standard library is needed.

```sh
python3 -B bounds.py > fresh.json
cmp fresh.json bounds.json
```

The script checks the endpoint arithmetic over the rationals. It also tests the loss on 927 choices of degree, grid and displacement, with degree bounds from 1 through 32. Each test covers **all** real polynomials of that degree bound with grid values in $[0,1]$ for that particular case.

For degree at most $d$, choose $d+1$ integer nodes $i$ in the grid. Solve for weights $w_i$ expressing $H(0)-H(k)=\sum_i w_i H(i)$ by interpolation. The program verifies the identity on every monomial of degree at most $d$. The sum of the positive weights gives an upper bound, even if the values at all other grid points are ignored. The cosine calculation only suggests nodes. The identities and inequalities are checked as rational statements. The [record](bounds.json) lists the closest comparison for each degree.

The tests cover zero approximation error on the specified grids. For arbitrary grids the proof uses a continuous polynomial comparison. [GridLoss.lean](../../Goldbach/GridLoss.lean) checks the implication from two explicit bounds and [AdaptiveBands.lean](../../Goldbach/AdaptiveBands.lean) checks the subsequent finite partition estimate. The analytic inputs to those bounds remain paper proofs.
