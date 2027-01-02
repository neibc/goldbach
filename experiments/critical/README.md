# Integer windows at the critical cutoff

[Paper, Corollary 3](../../papers/critical-columns.pdf) · [Lean statements](../../Goldbach/CriticalStatements.lean) · [Source](columns.py) · [Results](columns.json)

Run `python3 -B experiments/critical/columns.py` from the repository root with Python 3.10 or newer. The calculation uses only integer arithmetic. It checks the following individual samples. It does not test the asymptotic quantifiers in the criterion for RH.

Set $m=n^2$, $X=\lfloor((m+1)/m)^{m^2}\rfloor$. Count odd squarefree columns $a\le X/m$ with no odd squarefree multiple in $(X,2X]$.

| $n$ | Verified conclusion on the count | Method |
|---:|---:|---|
| 1, 3, 4 | 0 | Exhaustion |
| 2 | 1, at $a=7$ | Exhaustion |
| 126, 128, 243, 245 | 0 | Covering intervals for $X/a$ |
| 127 | At least 19 | Sieving cofactors |
| 187 | At least 2 | Sieving cofactors |
| 244 | At least 787,395 | Sieving cofactors |
| 395 | More than $2^{86}$ | Inclusion and exclusion |
| 733 | More than $2^{158}$ | Inclusion and exclusion |

## Endpoints

For $n\le4$, compute $X$ directly and compare two exhaustive tests. One marks the rows divisible by squares and looks for a multiple of each column. The other tests the quotients $j$ by trial division, using that $aj$ is squarefree precisely when both factors are squarefree and coprime.

For larger indices, `edge_bounds` encloses the rational power in multiples of $2^{-256}$. The two initial values for $(m+1)/m$ are rounded outwards. Every multiplication and squaring uses positive endpoints, rounding down on the left and up on the right. By induction on the binary exponentiation, flooring both final endpoints gives $X_-\le X\le X_+$. We use these bounds even if the two floors differ.

## Certifying an empty set

Write $i=\lfloor X/a\rfloor$. It suffices to cover the integers $i\ge m$.

For a block $[l,h]$ of possible $i$ with $2\le l\le h$, all primes in $(h,2l]$ must divide $a$. In fact any integer multiplier $b$ in that interval satisfies $b>X/a$ and $b\le 2X/a$. Also choose disjoint pairs of odd primes $p\le\sqrt{2l}<q\le h$ with $h<pq\le2l$. At least one member of each pair divides $a$. The primes are disjoint from those already forced, so a lower bound $D$ for $a$ is the product of the forced primes times the product of the smaller primes in the pairs. The latter primes need not themselves divide $a$. When $lD>X_+$ no such column exists. Otherwise we split the block. An unresolved singleton raises an error.

The finite recursion ends before $i=\max(2^{14},5m)$. The infinite tail has an elementary certificate. Write $P(v)=\prod_{p\le v}p$. Induction gives $P(v)\le4^v$ at integer $v\ge1$. For $v=2j+1$ with $j\ge1$, the primes in $(j+1,2j+1]$ divide $\binom{2j+1}j\le 2^{2j}$ by the two equal middle coefficients. Even $v>2$ adds no prime, and $v=1,2$ are immediate.

Now $\binom{2i}i\ge4^i/(2i+1)$. For each prime $p\le\sqrt{2i}$ its entire prime power in the binomial coefficient is at most $2i$, since each floor difference at a power of $p$ is 0 or 1. Larger primes occur at most once, and those in $(2i/3,i]$ have exponent zero. Thus

$$
\prod_{i<p\le2i}p\ge\frac{4^i}{(2i+1)(2i)^{\sqrt{2i}}4^{2i/3}}
\ge 2^{i/3}\qquad (i\ge2^{14}).
$$

Indeed for $2^k\le i<2^{k+1}$, the base-two logarithm of $(2i+1)(2i)^{\sqrt{2i}}$ divided by $i$ is at most $(1+2^{(k+2)/2})(k+2)/2^k$. This decreases for $k\ge14$ and starts below $1/3$. If $i\ge5m$, then $2^{i/3}>3^m>X$ since $32>27$ and $(1+1/m)^m\le e<3$. The forced product alone is too large. This tail argument is on paper. Only the finite blocks are run by the script.

## Lower bounds by constructing columns

Put $u=m$, $v=2(u+1)$, $z=\lceil\sqrt v\rceil$ and let $D$ be the product of all odd primes up to $z$ and primes in $(u,v]$. Use the inclusive integer window

$$
1+\left\lfloor \frac{X_+}{D(u+1)}\right\rfloor\le j\le
\left\lfloor \frac{X_-}{Du}\right\rfloor .
$$

For every squarefree $j$ avoiding primes up to $z$ and in $(u,v]$, the column $Dj$ is odd, squarefree and at most $X/m$. Every candidate odd multiplier lies in $(u,v]$ and shares a prime with $D$, since any composite in the interval has a prime factor at most $z$. These are distinct zero columns. Other choices of $u$ or $D$ may give more.

For $n=127,187,244$ the program marks all forbidden multiples, including squares of primes above $z$. At $244$ the window has 8,774,244 integers. The three successive counts are 839,205, 787,750 and 787,395.

For $395$ and $733$ the window has too many integers to enumerate. With length $L$ and last integer $b$, sieve first by primes through 71. Let $\delta=\prod_{p\le71}(1-1/p)$ and $E=2^{\pi(71)}$. The count is $\delta L$ with absolute error at most $E$ by inclusion and exclusion. Multiples of each additional forbidden modulus $h$ have count $\delta L/h$ with the same error since $h$ is coprime to the first primes. Let $F$ be the remaining forbidden primes, including those in $(u,v]$. A lower bound for the survivors is

$$
\delta L\left(1-\sum_{p\in F}1/p-1/z\right)
    -E\left(1+|F|+\lfloor\sqrt b\rfloor\right).
$$

Here $\sum_{p>z}1/p^2\le1/z$ by telescoping. The code rounds each reciprocal upwards in units of $2^{-64}$ and the final main term downwards. These are finite certificates with a mathematical explanation and a Python implementation. They have not been replayed in Lean.

## Two ranges of endpoints

[Corollary 3A](../../papers/critical-columns.pdf#page=2) · [Lean statements](../../Goldbach/BinaryStatements.lean) · [Source](switch.py) · [Results](switch.json)

Run `python3 -B experiments/critical/switch.py`. The base $g$ determines the digit count $\ell$ of $n$. Use $m=n^2$, $h=n\ell^5$, $A(q)=\lfloor(1+1/q)^{q^2}\rfloor$ for $q>0$ and $A(0)=1$. The integer endpoints are $L=A(\max(m-h,0))$ and $R=A(m+h)$. For each pair in the first two lines below the program proves that all columns are hit for every integer $1\le X\le L$, while at least one column vanishes for every integer $X\ge R$.

| Base | Indices | Result |
|---|---|---|
| 10 | 127, 244, 245, 733 | Both ranges. At 127 the left range has no columns |
| 1000 | 127, 187, 243, 244, 245, 395, 733 | Both ranges. At 733 at least $2^{1216}$ columns vanish for every $X\ge R$ |
| 10 | 2 | All columns are hit at $R=257$, so the upper range fails |
| Every base $\ge1000$ | 999 | One digit gives $R=A(999000)$. All columns are hit for $1\le X\le R$, so the upper range fails |

For the left side we use the block recursion above. At 999 it certifies 18 blocks for the larger endpoint $R$. In each case the bit length $s$ of the outward upper bound is checked against $3s\le\max(2^{14},5m)$, so the infinite tail is excluded as well. The code treats $q=0$ separately. The function `range_product` multiplies the factors in a balanced tree.

For the right side put $u=m$, $v=2(m+1)$, $z=\lceil\sqrt v\rceil$, and let $D$ be the product of the primes in $(2,z]$ and $(m,v]$. Now $b=X/(Dm)$ varies continuously in the estimate. The target interval for the cofactor is $(bm/(m+1),b]$. Let $\rho<1$ be the rounded-up reciprocal bound for $F$ and the large squares above. The same inclusion and exclusion gives a lower bound of

$$
f(b)=\delta(1-\rho)b/(m+1)-E(1+|F|+\sqrt b).
$$

Take $t=\lfloor\sqrt{R_-/(Dm)}\rfloor$ with $R_-\le R$ computed by outward rounding. Then $b\ge t^2>0$. The ratio $f(b)/b$ increases, so a positive integer lower bound for $f(t^2)$ works for all $X\ge R$. The field `guaranteed_log2_floor` gives the floor of the base-two logarithm of that certified lower bound. The base-two result over a consecutive range of **indices** has a separate [Lean proof](../../Goldbach/FiniteBinary.lean).

## The first missing column

Run `python3 -B experiments/critical/first.py` to reproduce [the two certificates](first.json) in [Section 3.8](../../papers/critical-columns.pdf). For integers $m\ge2$ and $j\ge m$ let $P_j$ be the least positive odd squarefree integer that shares a factor with every odd squarefree integer in $(j,2j]$. The first positive $X$ with any zero column equals $\min_{j\ge m}jP_j$. Indeed every zero column $a$ has $j=\lfloor X/a\rfloor$ and $a\ge P_j$. Conversely $P_j$ vanishes at $X=jP_j$.

For each row of this table put $D=\prod_{2<p\le s}p\prod_{k<p\le2k}p$ over primes.

| $n$ | $k$ | $s$ | $q$ | Bits in $kD$ |
|---:|---:|---:|---:|---:|
| 733 | 537,289 | 1,033 | 537,162 | 774,962 |
| 999 | 998,029 | 1,399 | 999,127 | 1,441,436 |

For $1\le X<(k+2)D$ the only zero column ever seen is $D$, present exactly for $kD\le X<\lceil(2k+3)D/2\rceil$. The program checks $A(q)<kD<(k+2)D<A(q+1)$. Thus checking just the endpoints $A(q)$ and $A(q+1)$ would miss this entire first interval.

The program uses three kinds of comparisons.

1. Exclude $j\ge5m$ by the infinite tail. Cover $[m,5m)$ outside $k,k+1$ by the blocks in the JSON file, using a product lower bound for each block.
2. At $k,k+1$, pair the odd small primes with distinct large ones. For 733, reserve four primes first. All six pairwise products of those four fall in $(j,2j]$, forcing at least three factors. Any product different from the minimum costs a factor of at least $(s+1)/s$, which rules out a second zero column below $(k+2)D$.
3. Check the first prime above $2k$ and the first two primes above $s$. The only candidate $D$ is forced to vanish until the valid row $(2k+3)D$ enters the interval.

These finite certificates use the [integer program](first.py) and the argument in the paper. They are outside the Lean proof.
