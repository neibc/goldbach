#!/usr/bin/env python3
"""Finite tests of the two half-lines. All inequalities use integers."""
from bisect import bisect_right
import json
from math import isqrt, prod

from columns import block_price, edge_bounds, primes, range_product, require


def edges(B, n):
    """The exponents q, including truncated subtraction."""
    require(B >= 2 and n >= 1)
    length = 0
    t = n
    while t:
        length += 1
        t //= B
    require(B**(length-1) <= n < B**length)
    h = n * length**5
    return max(n*n-h, 0), n*n+h


def lower_range(n, q):
    """Every column is hit for all 1 <= X <= A(q)."""
    m = n*n
    end = max(2**14, 5*m)
    if q == 0:
        require(m > 1)
        return dict(blocks=0, endpoint_upper_bits=1)
    _, x_hi = edge_bounds(q)
    # The tail inequality in the paper gives 2^(end/3) for every i >= end.
    require(3*x_hi.bit_length() <= end)
    ps = primes(2*end)
    count = 0
    stack = [(m, end-1)]
    while stack:
        i, j = stack.pop()
        if i * block_price(i, j, ps) > x_hi:
            count += 1
        elif i == j:
            raise ArithmeticError(("unresolved singleton", n, q, i))
        else:
            mid = (i+j)//2
            stack.extend([(mid+1, j), (i, mid)])
    return dict(blocks=count, first_tail_index=end, endpoint_upper_bits=x_hi.bit_length())


def upper_range(n, q):
    """At least one column vanishes for every integer X >= A(q)."""
    m = n*n
    v = 2*(m+1)
    z = isqrt(v-1)+1
    require(2 < z < m and v <= z*z)
    ps = primes(v)
    small = ps[:bisect_right(ps, z)]
    large = ps[bisect_right(ps, m):]
    d = prod(small[1:])*range_product(large, 0, len(large))
    x_lo, _ = edge_bounds(q)
    # W = X/(mD), so sqrt(W) >= t. The cofactor interval has length W/(m+1).
    t = isqrt(x_lo//(m*d))
    require(t > 0 and t*t*m*d <= x_lo)
    wheel = [p for p in small if p <= 71]
    other = [p for p in small if p > 71] + large
    scale = 1 << 64
    rho = sum((scale+p-1)//p for p in other) + (scale+z-1)//z
    require(rho < scale)
    # The lower bound is a*W/c - error*(1+len(other)+sqrt(W)).
    # Its ratio to W increases on W > 0. Evaluate at W=t^2.
    a = prod(p-1 for p in wheel)*(scale-rho)
    c = prod(wheel)*scale*(m+1)
    error = 1 << len(wheel)
    guaranteed = a*t*t//c - error*(1+len(other)+t)
    require(guaranteed > 0)
    return dict(z=z, wheel_end=wheel[-1], guaranteed_log2_floor=guaranteed.bit_length()-1)


def check_both(B, n):
    lo, hi = edges(B, n)
    return dict(base=B, n=n, q_minus=lo, q_plus=hi, left=lower_range(n, lo),
                right=upper_range(n, hi))


def tiny(X, m):
    """Return precisely the missing columns, by testing the rows directly."""
    def valid(k):
        return k % 2 == 1 and all(k % (j*j) for j in range(3, isqrt(k)+1, 2))

    return [d for d in range(1, X//m+1) if valid(d)
            and not any(t % d == 0 and valid(t) for t in range(X+1, 2*X+1))]


def counterexamples():
    require(tiny(1, 1) == [1])
    require(tiny(35, 4) == [7] and tiny(39, 4) == [])
    require(edges(10, 2)[1] == 6)
    x = 7**36//6**36
    require(x == 257 and tiny(x, 4) == [])
    # For any B >= 1000, n = 999 has a single digit.
    q = edges(1000, 999)[1]
    require(q == 999000)
    return dict(n_one_missing=[1], at_35=[7], at_39=[], decimal_n_two=x,
                all_bases_from_1000=dict(n=999, q_plus=q, all_hit_through_right_edge=lower_range(999, q)))


def main():
    cases = [(10, 127), (10, 244), (10, 245), (10, 733),
             (1000, 127), (1000, 187), (1000, 243), (1000, 244),
             (1000, 245), (1000, 395), (1000, 733)]
    print(json.dumps(dict(both=[check_both(B, n) for B, n in cases],
                          examples=counterexamples()), indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
