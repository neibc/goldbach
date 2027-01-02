# Exact divisor-sum minima on pairs of squarefree composites

Among the 35 selected pairs of parameters, 13 have a strictly smaller minimum with general coefficients than with a single product. The list includes cases selected for a strict gap. These are finite exact calculations. The proportion has no sampling interpretation, and the experiment gives no asymptotic estimate or Goldbach theorem.

## Replay

The verifier needs only `verify.py`, `certificates.json` and the Python standard library. From this directory run

```sh
python3 -B verify.py
python3 -B solve.py | cmp - certificates.json
python3 -B interval.py | cmp - interval.json
```

The second command regenerates the certificates and compares their bytes. The third command independently checks the full interval at 1978, including the mixed rows and a second optimization with a penalty. All three scripts use ordinary Python 3.10 or later. In the verifier the six output columns are `N D cc rough optimum product`. The final line reads `Verified 35 cases, 13 strict product gaps.`

## Problem

For even $N$ use all ordered pairs $x+y=N$ with $N/3\le x\le 2N/3$, $\gcd(x,y)=1$ and both entries odd squarefree composites. Write $C$ for this set. The program minimizes $\sum_C P(x,y)$ with one table of free real coefficients on the entire interval subject to

$$
 P(x,y)=\sum_{\substack{d\mid x,\ e\mid y\\ d,e\le D}} c_{de}\ge0
 \quad ((x,y)\in C),\qquad c_{11}=1.
$$

The product comparison allows $P(x,y)=F(x)G(y)$ with independent real one-variable divisor sums supported on indices through $D$. A rank-one coefficient array with $c_{11}=1$ can be rescaled to make both constant coefficients one. Only the product is required to be nonnegative on $C$. The comparison includes asymmetric choices of the factors.

Every pair on which both entries have no prime divisor $\le D$ contributes exactly one. Thus `rough` is always a lower bound. A general coefficient array can do better than a product while still costing considerably more than this floor.

| $N$ | $D$ | Ordered pairs | Both rough | General | Product |
|---|---|---|---|---|---|
| 1,978 | 7 | 72 | 6 | 17 | 20 |
| 10,578 | 13 | 330 | 34 | 146 | 309/2 |
| 16,314 | 11 | 616 | 120 | 311 | 623/2 |
| 16,524 | 11 | 524 | 102 | 258 | 260 |
| 22,350 | 13 | 568 | 164 | 655/2 | 655/2 |
| 23,730 | 19 | 432 | 134 | 239 | 245 |
| 27,360 | 5 | 640 | 640 | 640 | 640 |
| 27,360 | 7 | 640 | 376 | 376 | 376 |
| 27,360 | 11 | 640 | 254 | 376 | 376 |
| 27,360 | 13 or 15 | 640 | 180 | 354 | 362 |
| 28,860 | 17 | 624 | 192 | 365 | 366 |
| 31,740 | 13 | 762 | 234 | 428 | 444 |
| 32,070 | 19 | 906 | 176 | 1035/2 | 1051/2 |
| 34,200 | 13 | 858 | 266 | 490 | 999/2 |
| 1,081,080 | 17 | 23,660 | 19,406 | 19,406 | 19,406 |
| 1,081,080 | 19 | 23,660 | 16,136 | 19,406 | 19,406 |
| 1,081,080 | 23 | 23,660 | 13,822 | 19,406 | 19,406 |
| 1,081,080 | 29 | 23,660 | 12,108 | 57616/3 | 172936/9 |
| 1,081,080 | 31 | 23,660 | 10,668 | 55396/3 | 166334/9 |

For each of the next rows read the sequences in cutoff order $5,7,11,13,15$. Here both optima agree. Eliminating the prime 3 on each side attains the first four entries. Eliminating 3 and 5 on each side attains the last.

| $N$ | Ordered pairs | Both rough | Common optimum |
|---|---|---|---|
| 50,002 | 2980 | 522, 304, 214, 152, 152 | 992, 992, 992, 992, 522 |
| 500,002 | 33584 | 6562, 4208, 3132, 2392, 2392 | 11778, 11778, 11778, 11778, 6562 |
| 2,097,152 | 154936 | 32178, 21362, 16216, 12790, 12790 | 56252, 56252, 56252, 56252, 32178 |

## Three optimizations at 1978

The [direct enumeration](interval.py) uses no generated certificates. It counts the whole interval and checks the two identities in [Section 2](../../papers/joint-divisors.pdf#page=5) on all 49 basis elements. The 20 prime pairs are ordered. With a nonnegative table value on every composite pair, the best score before rounding is 3 for a joint table and 0 for a product. Adding a floor $P\ge-s$ on every row, with $s\ge0$, gives $\min(3,6s)$. Only the mask pairs $(1,105)$ and $(105,1)$ are new when the mixed rows are included.

In the third problem drop both sign conditions and charge $K\ge2$ for each unit of negative value on composite pairs. The score is $20-\sum_C \max(P,(1-K)P)$. Its maximum is $\max(14-4K,3)$. In [the output](interval.json), `before_penalty` records the raw score of the second table, 14. Subtract $4K$ since the value is $-1$ on four rows. The other table costs 17 for every $K$.

The vectors in `replacement_masses` are the total replacement weights for each unordered orbit, including both orientations. Divide by the orbit counts to obtain weights $0\le w_i\le K$. The program checks that they preserve the 48 nonconstant moments while reducing total mass by 14 or 17, respectively. Interpolate between the two vectors and keep the latter for $K\ge11/4$. Since $\max(P_i,(1-K)P_i)\ge (1-w_i)P_i$, these mass reductions prove matching bounds for every real $K\ge2$.

[Lean](../../Goldbach/JointPrice.lean) proves the full penalty formula for real parameters, separately from this calculation.

## What is checked

A mask $a$ is the product of the primes through $D$ dividing $x$. For squarefree $x$ it equals $\gcd(x,D!)$. For any $d\le D$, $d\mid x$ if and only if $d\mid a$. The corresponding mask $b$ for $y$ is coprime to $a$. There are at most $3^{\pi(D)-1}$ ordered mask pairs for $D\ge2$. At $N=2097152,D=15$ the 154936 ordered pairs compress to 122 unordered mask pairs.

The generator counts $x<N/2$ and reflects each pair. A composite cannot give a coprime diagonal pair. The verifier enumerates the full closed interval with both orientations, independently counts prime divisors and repeated factors, and groups by factorial gcd. The generator sieves by marking composites and removing square multiples. For the cases listed here both methods use a linear-size byte array in the greatest $N$.

The problem is invariant under interchange of the two coordinates. Averaging an array with its transpose preserves feasibility and cost. Nonconstant diagonal terms and indices with $\gcd(d,e)>1$ vanish identically. Each `primal` record $[d,e,v]$ with $d<e$ assigns $v$ to **both** $c_{de}$ and $c_{ed}$. All other entries except $c_{11}=1$ are zero.

On unordered mask pairs write $A$ for the resulting nonconstant incidence matrix and $m$ for the counts including both orientations. The generator solves $\max m^T Au$ subject to $Au\le1$, splitting the free vector $u=-c$ into positive and negative parts. Its integer tableau starts with slack variables basic. Each pivot tracks the common denominator, checks exact division and resolves ties by the smallest variable index. The slack prices supply the nonnegative deficits. The verifier uses no simplex calculation.

For this section write $v_i$ for one minus the replacement weight $w_i$ of the [paper](../../papers/joint-divisors.pdf). In the ordered problem $v_i$ has only the upper bound $v_i\le1$. It may be negative. For each unordered pair of masks $a\le b$, `deficits` gives the total $\lambda_{ab}=\sum_i(1-v_i)$ over that orbit. An omitted entry means zero deficit. Split a deficit equally between the two orientations when $a<b$ and uniformly among identical rows in each orientation. For every $(d,e)\ne(1,1)$ in the full square, the checker verifies $\sum_{d\mid x_i,\ e\mid y_i}v_i=0$. Thus

$$
 \sum_i P_i \ \ge\ \sum_i v_iP_i\ =\ \sum_i v_i.
$$

Equality of the primal and dual totals proves optimality even among arbitrary real, asymmetric coefficient arrays. The checker also tests $P_i(1-v_i)=0$ and checks every rational number exactly.

## Why the product comparison is exact

When `vertices` is zero, a product attaining the same total as the general minimum was verified using both factors $1+\sum_{d>1}c_{1d}[d\mid x]$. This gives both bounds immediately. Zero is a flag for the shortcut.

In all remaining cases, every mask $a$ occurring on either side occurs against 1 in both orientations. The product condition therefore forces both factors separately nonnegative on every such mask. The verifier checks these incidences. Discarding invisible divisors gives one polyhedron for each factor, with inequalities $1+\sum_{d>1,\ d\mid a}f_d\ge0$. Every visible index $d>1$ itself occurs as a mask, so the rows with $a=d$ contain a unit triangular minor. In particular the polyhedron contains no line.

For fixed feasible $G$, cost is linear up to a constant in the coefficients of $F$ and bounded below by zero. At a point where the tight rows have deficient rank, move in their common kernel in a non-increasing direction. A strictly decreasing direction must meet a new constraint because cost is bounded below. With zero slope at least one direction meets a new constraint because there is no line. The new tight row increases rank. Repetition gives a vertex without increasing cost. Now do the same with $G$ for that fixed vertex. This proves that a pair of vertices suffices. The verifier solves every full-size subsystem by integer elimination, discards infeasible intersections and checks every ordered vertex pair.

`unseen` counts unordered coprime pairs of observed individual masks absent from the pair table. `negative_unseen` counts those on which the displayed certificate has a negative value. A positive count limits the use of that particular array outside the tested support.

## An integer example with $N=27360$ and $D=13$

The visible nonconstant indices are $7,11,13$. The entire table of unordered masks, with both orientations in its counts, is small.

| Masks | Count | Deficit |
|---|---|---|
| 1, 1 | 180 | 0 |
| 1, 7 | 152 | 0 |
| 1, 11 | 90 | 0 |
| 1, 13 | 74 | 0 |
| 1, 77 | 20 | 120 |
| 1, 91 | 14 | 98 |
| 1, 143 | 10 | 0 |
| 7, 11 | 38 | 6 |
| 7, 13 | 36 | 4 |
| 7, 143 | 4 | 36 |
| 11, 13 | 22 | 22 |

Use $P=1-[7\mid xy]-[11\mid x,\ 13\mid y]-[13\mid x,\ 11\mid y]$. The three subtractions never overlap on these rows. Coprimality gives $[7\mid xy]=[7\mid x]+[7\mid y]$. The cost is $640-264-22=354$. For the six symmetrized moments with indices $(1,7),(1,11),(1,13),(7,11),(7,13),(11,13)$ the counts and deficits give the same vector $(264,184,160,42,40,22)$. The dual total is $640-286=354$. All deficits are even. One can assign half to a single row of each orientation, leaving every other $v_i$ at 1, to realize integer dual weights.

For the product, write a factor as $1-\sum u_p[p\mid x]$. The constraints are $u_p\le1$ and $u_p+u_q\le1$ for $p\ne q$. Negative $u_p$ can be raised to zero without raising cost. If $S=\sum u_p\le1$, the resulting vector is a convex combination of zero and the unit vectors. If $S\ge1$, use weight $2(S-1)$ on $h=(1/2,1/2,1/2)$ and weights $1-S+u_p$ on the three unit vectors. Zero is dominated by any unit vector. In the order $e_7,e_{11},e_{13},h$, four times the product costs are

$$
 \begin{pmatrix}
 1504&1748&1792&1506\\
 1748&1824&1916&1648\\
 1792&1916&1920&1694\\
 1506&1648&1694&1448
 \end{pmatrix}.
$$

The best product costs $1448/4=362$. This example uses the absence of the coprime mask pairs $(11,91)$ and $(13,77)$. The displayed $P$ would be negative on both.

## A strict gap with every coprime combination present

For $N=16314,D=11$, the individual masks are $1,5,7,11,35,55,77$. Every coprime combination of these masks occurs. The mask $385$ is absent as a single coordinate. Thus the same four factor choices apply, now in prime order $5,7,11$. The best product uses $h$ twice and costs $623/2$. Four times the cost matrix is

$$
 \begin{pmatrix}
 1296&1568&1640&1312\\
 1568&1560&1748&1432\\
 1640&1748&1824&1534\\
 1312&1432&1534&1246
 \end{pmatrix}.
$$

Keep the three coefficients $c_{1p}=-1/2$ and their transposes. Replace $c_{5,7}$ by zero and $c_{5,11},c_{7,11}$ by $1/2$, also changing the transposes. All values remain nonnegative. With at most two primes across both masks the single-index terms suffice. With three primes one is on one side and two on the other, so at least one positive cross term is active. The three symmetrized cross counts are $70,40,28$. The improvement over the product is $(70-40-28)/4=1/2$. The dual confirms a minimum of 311. The strict gap here uses no missing coprime combination among the observed individual masks.

The certificates concern nonnegativity on the specified composite pairs only. Stronger support requirements could change either minimum.
