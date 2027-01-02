#!/usr/bin/env python3
"""The first interval of zero columns, with exact endpoints given by products."""
from bisect import bisect_right
from itertools import combinations
import json
from math import prod

from columns import block_price, edge_bounds, primes, range_product, require


def local_price(j, s, ps, clique):
    """A lower bound for d when j=floor(X/d), with rigidity near equality."""
    forced = range_product(ps, bisect_right(ps, j), bisect_right(ps, 2*j))
    if clique:
        require(ps[bisect_right(ps, clique[0]-1):bisect_right(ps, clique[-1])] == clique)
        require(len(clique) == 4 and clique[-2] == s and clique[-1] <= j)
        for p, q in combinations(clique, 2):
            require(j < p*q <= 2*j)
    # All but at most one prime of the clique are required. For the remaining
    # small primes use disjoint pairs with different large primes.
    start = clique[0] if clique else s+1
    bound = clique[-1] if clique else s
    small = ps[1:bisect_right(ps, start-1)]
    used = set()
    for p in small:
        idx = bisect_right(ps, min(j, (2*j)//p)) - 1
        while idx >= 0 and ps[idx] in used:
            idx -= 1
        require(idx >= 0)
        q = ps[idx]
        require(p <= s < q and bound < q <= j and j < p*q <= 2*j)
        used.add(q)
    return forced*prod(small)*prod(clique[:-1]), len(used)


def cover(first, last, target, ps):
    """Certify l*price >= target throughout each block [l,h]."""
    i = first
    blocks = []
    while i <= last:
        j = min(last, i+i//3)
        while i*block_price(i, j, ps) < target:
            require(i < j)
            j = i + (j-i)//3
        blocks.append([i, j])
        i = j+1
    return blocks


def check(n, k, s, exponent, clique=()):
    m = n*n
    end = 5*m
    require(2**14 <= end and m <= k < k+2 < end)
    ps = primes(2*end)
    require(2 < s < k and ps[bisect_right(ps, s)-1] == s)
    # D has every odd prime through s and every prime in (k,2k].
    u = bisect_right(ps, s)
    D = prod(ps[1:u])*range_product(ps, bisect_right(ps, k), bisect_right(ps, 2*k))
    require(ps[u]*ps[u+1] > 2*k+2)
    require(ps[bisect_right(ps, 2*k)] == 2*k+3)
    X0 = k*D
    X1 = ((2*k+3)*D+1)//2
    X2 = (k+2)*D
    require(X0 < X1 < X2 and 2*(X1-1) < (2*k+3)*D <= 2*X1)
    # Any missing d in a local block satisfies d >= D. If unequal then
    # d/D >= (s+1)/s, by the disjoint pairs, clique and forced factors.
    require(k*(s+1) >= (k+2)*s)
    local = []
    for j in (k, k+1):
        price, pairs = local_price(j, s, ps, clique)
        require(price == D)
        local.append(pairs)
    require(3*X2.bit_length() <= end)
    blocks = cover(m, k-1, X2, ps) + cover(k+2, end-1, X2, ps)
    # The entire first run lies strictly between adjacent integer endpoints.
    _, upper = edge_bounds(exponent)
    lower, _ = edge_bounds(exponent+1)
    require(upper < X0 and X2 < lower)
    return dict(n=n, m=m, k=k, s=s, D_bits=D.bit_length(), X0_bits=X0.bit_length(),
                pairs=local, clique=list(clique), other_blocks=blocks,
                tail_start=end, lower_exponent=exponent)


def main():
    print(json.dumps([check(733, 537289, 1033, 537162, [1021, 1031, 1033, 1039]),
                      check(999, 998029, 1399, 999127)], indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
