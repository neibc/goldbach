# When do the columns separate?

For each odd squarefree $n$ in $(X,2X]$, form a row with a one in column $d$ if $d$ divides $n$. Include the odd squarefree columns from $1$ through $D$. [Coefficient recovery](../../papers/exact-covers.pdf) proves full column rank for any fixed power cutoff $D=X^\gamma$ with $0<\gamma<1$, once $X$ is sufficiently large. These finite examples show why the threshold on $X$ matters.

Run from this directory with Python 3.10 or later. Only the standard library is needed.

```sh
python3 -B rank.py > fresh.json
cmp fresh.json rank.json
```

## Exact first dependencies

The program inserts columns in order, eliminating with exact rational arithmetic. At the first dependency it clears denominators and substitutes the reported relation back into every row, using direct divisibility tests.

| $X$ | First dependent column | Relation among columns $v_d$ |
|---:|---:|---|
| 64 | 21 | $v_{21}=v_{15}$ |
| 256 | 65 | $v_{35}=v_{55}+v_{65}$ |
| 512 | 91 | $v_{91}=v_{77}$ |
| 1,024 | 143 | $v_{143}=0$ |

At $X=64$, both 15 and 21 divide just one eligible integer, 105. Every entry in [the record](rank.json) uses both endpoints exactly as stated.

## Larger full-rank examples

The program checks the prime supply in the proof of Proposition 16 on $[Y,X]$. It suffices to test $Y$ and the primes in $(Y,X]$ since $\pi(tx)-\pi(x)$ can only decrease at a prime. This tests the finite version explained after the proposition. The [Lean theorem](../../Goldbach/Recovery.lean) assumes the supply on the whole half-line.


| $X$ | $D$ | $Y$ | $K$ | $t$ | Minimum supply | Rows | Rank / columns |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 65,536 | 327 | 200 | 2 | 7/5 | 13 | 26,558 | 134 / 134 |
| 131,072 | 374 | 350 | 3 | 5/4 | 14 | 53,114 | 151 / 151 |
| 262,144 | 504 | 520 | 4 | 19/16 | 15 | 106,251 | 206 / 206 |

Each rank is also checked directly by elimination modulo two. Full column rank there gives a square minor with odd determinant over the integers and thus full column rank over the reals. This implication is one-way.

## Zero columns

For $X=2^u$, with $u$ equal to 60, 70, 80, 90, 100 and 120, the script tests the construction following Proposition 16 at $D=\lfloor 2X/\log X\rfloor$. It finds an odd squarefree $d\le D$ and checks every odd multiplier $m$ in $(X/d,2X/d]$. Each shares a prime factor with $d$, so $dm$ fails squarefreeness. No large matrix is needed. For $u=60$ the witness is $55{,}439{,}790{,}850{,}414{,}005$. The cutoffs are certified by rational bounds for $\log 2$.

These witnesses illustrate two different causes of rank failure. The code does not locate an asymptotic transition.

## Constructing a left inverse

[The prime test](../../papers/prime-gaps-rank.pdf) asks for one prime per column. Raise each prime factor of $d$ above $Y$ to the next prime to form $d^+$. We search for the first prime $p>Y$ with $dp>X$ and check $d^+p\le Z$. The row interval is $(X,Z]$.

```sh
python3 -B inverse.py > fresh.json
cmp fresh.json inverse.json
```

The script retains only columns passing the test and treats all other coefficients as zero. Each slice is undone by a signed sum over one or two larger sets of primes. The resulting rows form an integer combination matrix $C$. The program checks that $CM$ is lower triangular with ones on the diagonal. Forward elimination then constructs $B$ with $BM=I$. It checks each entry of the product by accumulating divisors of the supported row indices. For $D\le800$ it also recomputes the product directly from the divisibility predicate.

At $X=24$, $Z=48$, $Y=3$, $D=5$, all three columns pass. The equations for $A(n)=\sum_{d\mid n}a_d$ with these three possible coefficients are

$$
 a_1=A(29), \qquad a_3=A(33)-A(29),\qquad a_5=A(35)-A(29).
$$

The final test prime for $d=5$ is 5 itself. The construction uses row 35. The number 25 would fail the squarefree condition.

| $X$ | $Z$ | $Y$ | $D$ | Columns passing / total | Largest row norm of $C$ | Largest row norm of $B$ |
|---:|---:|---:|---:|---:|---:|---:|
| 24 | 48 | 3 | 5 | 3 / 3 | 1 | 2 |
| 64 | 128 | 3 | 21 | 9 / 10 | 2 | 8 |
| 65,536 | 131,072 | 22 | 3,000 | 1,214 / 1,214 | 4 | 998 |
| 262,144 | 393,216 | 38 | 6,500 | 2,635 / 2,635 | 4 | 1,388 |
| 262,144 | 1,048,576 | 6 | 17,100 | 6,931 / 6,931 | 8 | 62,768 |

Row norms here mean sums of absolute values. The small bound in the paper is for the first matrix $C$. The numerical difference between the last two columns illustrates what can happen during elimination. The [record](inverse.json) gives all ten tests and the smallest inverse in full. A miss by the prime test does not imply dependence.

## Distinguishing two obstructions

[The test](obstructions.py) computes each column in two ways. The first checks divisibility on the rows. The second enumerates odd squarefree $m$ in $(X/d,CX/d]$ with $\gcd(m,d)=1$. It compares all 107,540 columns from 2,036 matrices, taking $X=2,2.5,\ldots,256$, $D=X$ and $C$ in $\{5/4,3/2,2,3\}$. The endpoints use integer arithmetic. [The record](obstructions.json) includes the first five possible indices of two matrices, restricted to odd squarefree indices.

| $X$ | $C$ | $D$ | Rows with a one in column 3 | Rows with a one in column 5 |
|---:|---:|---:|---|---|
| 10 | 2 | 5 | 15 | 15 |
| 11 | 2 | 5 | 15, 21 | 15 |

In the first small matrix the columns are nonzero but linearly dependent. In the second, column 1 is isolated at row 13. Subtract row 13 from rows 21 and 15 to recover the other two coefficients.

A separate distinction matters even for the zero test. Every odd prime in $(X/d,CX/d]$ must divide $d$ if its column is zero. The converse can fail. For $X=143$, $C=3/2$ and $d=13$ the only such prime is 13, but the composite multiplier 15 supplies row 195. We found 82 columns with at least one eligible prime, all eligible primes blocked and a composite multiplier still available.

The same file tests the finite product inequality of [PrimeMoment.lean](../../Goldbach/PrimeMoment.lean) in 2,304 cases. For $Y<p\le D$ put $w_p=(p^+/p)^k$, where $p^+$ is the next prime and $k$ is 1, 2 or 4. It expands the left side over squarefree divisors and checks the bound using exact fractions.

$$
\sum_{d=1}^D \prod_{\substack{Y<p\le D\\p\mid d}} w_p
\ \le\ D\prod_{Y<p\le D}\left(1+\frac{w_p-1}{p}\right).
$$

The sum includes even and nonsquarefree $d$. Each omitted candidate would contribute a nonnegative amount.

```sh
python3 -B obstructions.py > fresh.json
cmp fresh.json obstructions.json
```
