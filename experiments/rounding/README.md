# An exact finite example of deterministic color rounding

The calculation fixes nine random colors in three blocks. For all 468 block prefixes, the moment calculation and a separate enumeration of ordered sums gave exactly the same conditional expectation. All 2,420 selected sums telescoped, and all 40 final cell tables passed the residual checks.

The data are artificial. This example omits the construction of the sieve probabilities, the full test family, logarithmic weights and the large-scale estimates. It does not implement the full algorithm, test an asymptotic error bound or prove a Goldbach statement.

## Reproduction

Use Python 3.9 or later with assertions enabled. The program uses only the standard library. Run these commands in this directory to compare the output with the saved record.

```sh
python -B rounding.py > fresh.json
cmp fresh.json rounding.json
```

With an existing local Python installation, the equivalent check using uv is

```sh
uv run --offline --no-project python -B rounding.py | cmp - rounding.json
```

The program uses integers and exact rational arithmetic. In `rounding.json`, fractions are strings such as `"4/9"`. Each block lists all five candidate expectations at each decision, the selected color, the potential before and after the choice, and their ratio. A failed assertion stops the calculation.

## Sites and probabilities

The domain is $1\le n\le75$. Primes have the fixed label $P$. Each row of the following table gives the numerators of five mutually exclusive probabilities, all with denominator 12. The nine listed sites are squarefree composites, and their labels are initially independent across sites. Every other nonprime is empty.

| Block endpoint $Y$ | $n$ | Empty | $B$ | $A_1$ | $A_2$ | $A_3$ | Chosen |
|---|---|---|---|---|---|---|---|
| 16 | 10 | 1 | 1 | 6 | 2 | 2 | $A_1$ |
| 16 | 14 | 1 | 1 | 1 | 8 | 1 | $A_2$ |
| 16 | 15 | 2 | 6 | 1 | 1 | 2 | Empty |
| 32 | 21 | 1 | 1 | 1 | 1 | 8 | $A_3$ |
| 32 | 22 | 7 | 2 | 1 | 1 | 1 | Empty |
| 32 | 26 | 1 | 1 | 3 | 5 | 2 | Empty |
| 64 | 33 | 1 | 8 | 1 | 1 | 1 | $B$ |
| 64 | 35 | 1 | 8 | 1 | 1 | 1 | $B$ |
| 64 | 55 | 1 | 1 | 8 | 1 | 1 | $A_1$ |

We chose these probabilities to exercise every outcome, allowing unequal probabilities for the $A_i$. The values $k=3$ and $r=2$ are parameters of this example only. Write $T=P\cup B$. In each block $Y/2<n\le Y$, earlier sites keep their chosen indicators and later sites retain their fractional values. Only sites in the current block can change.

## Selected sums

We use $N\in\{18,28,29,37,43,50,56,68,69,76\}$ in all three blocks. In particular $N\le Y^2$. Odd targets let the coprimality filter admit even composite sites. Both interval endpoints are included.

* **Rows.** For $a\in\{1,2,3,5\}$ set $h=\lfloor(N-1)/a\rfloor$. Sum $f(u)F(N-au)$ over $1\le u\le h$ or $\lfloor h/2\rfloor+1\le u\le h$, imposing $\gcd(au,N)=1$. The six masks are $1$, the prime indicator of $u$, $\mu(u)$, $\lambda(u)$, $\mu(au)$ and $\lambda(au)$, with $\lambda$ the Liouville function. The four fields are $T,A_1,A_2,A_3$. This gives 1,920 labeled rows, including empty sums when $\gcd(a,N)>1$.
* **Pairs.** Sum $F(n)G(N-n)$ over $1\le n\le N-1$ or $1\le n\le\lfloor N/2\rfloor$ with $\gcd(n,N-n)=1$. Use all 25 ordered choices from $T,A_1,A_2,A_3,P$, including the fixed $P,P$ test. This gives 500 labeled sums.

Each field denotes either its indicator or its current fractional value. Equal sums with distinct labels retain their multiplicities. No other targets, multipliers or windows enter the potential.

## Conditional expectations

For one test, let $S$ be the full sum after assigning the current block minus its value at block entry. In a row, each active site occurs at most once. In a pair sum, group both available orientations of the same unordered pair before taking moments. There is no coprime diagonal at these targets. Within a test, the groups use disjoint sets of random sites. Different tests may share sites.

For every group the script verifies zero mean at block entry and absolute change at most 2 for each local assignment. Let $M$ count groups whose change is not identically zero. Keep this count fixed throughout the block, including after a partial assignment. The potential is

$$
\Phi=\sum_{\text{tests with }M>0}\frac{S^4}{M^2}.
$$

At a prefix of chosen sites, each group has a conditional distribution on its remaining sites. For independent group sums $X,Z$ the program computes moments through $j=4$ by

$$
\mathbb E[(X+Z)^j]=\sum_{h=0}^j \binom{j}{h}\mathbb E[X^h]\mathbb E[Z^{j-h}].
$$

The implementation scales each change by $12^2$ and carries the total probability mass in moment zero. It then divides out both factors. At each site in increasing order it selects the least conditional expectation, breaking ties in table column order. The weighted average of the five candidates must equal the preceding expectation. Monotonicity applies within each block, whose potential is defined relative to its own entry state.

For an independent check of this recurrence, `exhaustive` evaluates the original ordered sums under each of the $5^3=125$ assignments in a block. It counts varying groups directly from the nonzero affected terms at entry. A row site occurs once, and every affected pair product vanishes when its active sites are empty. These facts justify the count for this example. The program checks every ordered change against the grouped value and verifies zero mean for every test. It computes the conditional expectation at every prefix by averaging complete assignments with their exact probabilities. Each block contributes $1+5+25+125=156$ prefixes, including branches outside the chosen path. The full calculation compares 907,500 ordered changes. This enumeration is local to each block with the earlier choices fixed. It does not enumerate all $5^9$ global assignments.

Two examples show why the implementation keeps both the ordering and the fractional state.

* At $N=68$ the two orders of $(33,35)$ in $T,T$ use the same Bernoulli product with mean $4/9$. The variance of its centered contribution is $20/81$ for one order and $80/81$ for both. Treating the orders as independent would give $40/81$. The script also checks the fourth moments.
* At $N=76$ the full $A_3,A_1$ sum starts at $65/144$ from the two orders of $(21,55)$. Its successive changes are $0,31/144,1/3$, so it ends at 1. After the middle block, 21 already has label $A_3$ while 55 still has probability $2/3$ of $A_1$. Among all selected tests, 597 have nonzero changes in more than one block.

## Signed cell arithmetic

On the final sets put $D=\bigcup_i A_i$, $U=D\cup B$ and $W=1_D-1_B$. In a cell $XY$ use the corresponding indicators or signed weight on the ordered coprime pairs above. Test both pair weights $1$ and $n/N$ on both windows for each target. The second weight distinguishes the two orientations even in a full window.

Let $R=PP$ and use the arbitrary reference $m_0=1/3$, unrelated to the group count $M$. For the eight cells $TT,TD,DT,DD,TP,PT,DP,PD$ put $e_{XY}=XY-s_Xs_Ym_0$ with $s_T=s_D=k$ and $s_P=1$. Write $E=\max |e_{XY}|$ over these eight cells. The following rows are checked by evaluating each left side directly.

| Cell | Reference value | Added residual | Absolute bound on residual |
|---|---|---|---|
| $BB$ | $k(k-2)m_0+R$ | $b=e_{TT}-e_{TP}-e_{PT}$ | $3E$ |
| $DB$ | $k(k-1)m_0$ | $d=e_{DT}-e_{DP}$ | $2E$ |
| $BD$ | $k(k-1)m_0$ | $c=e_{TD}-e_{PD}$ | $2E$ |
| $WW$ | $R$ | $e_{DD}-d-c+b$ | $8E$ |
| $UU$ | $4k(k-1)m_0+R$ | $e_{DD}+d+c+b$ | $8E$ |

For the full unit-weight window at $N=68$, the actual values are $TT=6$, $TP=PT=R=4$ and $BB=2$. At $N=43$ with weight $n/N$, the full window gives $DB=10/43$, $BD=33/43$ and $WW=-1$. These are checks of bilinear identities. The size of $E$ has no analytic significance here.
