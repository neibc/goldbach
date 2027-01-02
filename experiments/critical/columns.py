#!/usr/bin/env python3
"""Exact checks for the integer windows in Corollary 3. Standard library only."""
from bisect import bisect_right
import json
from math import gcd, isqrt, prod


def require(ok):
    if not ok:
        raise ArithmeticError("Certificate check failed")


def primes(limit):
    flag = bytearray(b"\1") * (limit + 1)
    flag[:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if flag[p]:
            flag[p*p::p] = b"\0" * ((limit-p*p)//p+1)
    return [i for i, yes in enumerate(flag) if yes]


def edge_bounds(m):
    """Outward rounded positive products with 256 fractional bits."""
    bits = 256
    scale = 1 << bits
    a, r = divmod((m+1)*scale, m)
    b = a + int(r != 0)
    lo = hi = scale
    j = m*m
    while j:
        if j & 1:
            lo = lo*a >> bits
            hi = (hi*b + scale-1) >> bits
        j >>= 1
        if j:
            a = a*a >> bits
            b = (b*b + scale-1) >> bits
    return lo >> bits, hi >> bits


def tiny(n):
    """Exhaustive check by a row sieve and separately by multipliers."""
    m = n*n
    x = (m+1)**(m*m) // m**(m*m)
    lo, hi = edge_bounds(m)
    require(lo <= x <= hi)
    rows = bytearray(b"\0\1")*(x+1)
    for j in range(3, isqrt(2*x)+1, 2):
        sq = j*j
        rows[sq::sq] = b"\0" * ((len(rows)-1)//sq)
    cutoff = x//m
    via_rows = [d for d in range(1, cutoff+1, 2) if rows[d] and
                rows[(x//d+1)*d:2*x+1:d].find(1) == -1]
    good = bytearray(b"\1")*(cutoff+1)
    good[::2] = b"\0" * (cutoff//2+1)
    for p in primes(isqrt(cutoff)):
        good[p*p::p*p] = b"\0" * (cutoff//(p*p))
    via_mult = []
    for d in range(1, cutoff+1, 2):
        if not good[d]:
            continue
        first = (x//d+1) | 1
        for u in range(first, 2*x//d+1, 2):
            if gcd(d, u) == 1 and all(u % (j*j) for j in range(3, isqrt(u)+1, 2)):
                break
        else:
            via_mult.append(d)
    require(via_mult == via_rows)
    return dict(n=n, X=x, cutoff=cutoff, zero_columns=via_rows)


def range_product(values, start, stop):
    """A balanced product keeps the large integer certificates inexpensive."""
    if stop - start <= 64:
        return prod(values[start:stop])
    mid = (start + stop)//2
    return range_product(values, start, mid)*range_product(values, mid, stop)


def block_price(i, j, ps):
    """Lower bound for a silent divisor with floor(X/d) in [i,j], 2 <= i <= j."""
    require(2 <= i <= j)
    if j >= 2*i:
        return 1
    forced = range_product(ps, bisect_right(ps, j), bisect_right(ps, 2*i))
    z = isqrt(2*i)
    used = set()
    for p in reversed(ps[1:bisect_right(ps, z)]):
        idx = bisect_right(ps, max(z, j//p))
        while idx < len(ps) and ps[idx] in used:
            idx += 1
        if idx < len(ps):
            q = ps[idx]
            if p*q <= 2*i and q <= j:
                require(j < p*q and p <= z < q)
                used.add(q)
                forced *= p
    return forced


def empty(n):
    """Certify emptiness below the central binomial coefficient tail."""
    m = n*n
    end = max(2**14, 5*m)
    ps = primes(2*end)
    _, x_hi = edge_bounds(m)
    stack = [(m, end-1)]
    count = 0
    while stack:
        i, j = stack.pop()
        if i*block_price(i, j, ps) > x_hi:
            count += 1
        else:
            if i == j:
                raise ArithmeticError((n, i, "unresolved"))
            mid = (i+j)//2
            stack.extend([(mid+1, j), (i, mid)])
    return dict(n=n, first_tail_index=end, certified_blocks=count, zero_columns=[])


def completion_window(n):
    u = n*n
    v = 2*(u+1)
    z = isqrt(v-1)+1
    require(2 < z < u and v <= z*z)
    ps = primes(v)
    small = ps[:bisect_right(ps, z)]
    large = ps[bisect_right(ps, u):]
    d = prod(small[1:])*prod(large)
    x_lo, x_hi = edge_bounds(u)
    left = x_hi//(d*(u+1))+1
    right = x_lo//(d*u)
    require(1 <= left <= right)
    require((u+1)*d*left > x_hi >= x_lo >= u*d*right)
    return small, large, z, left, right


def mark(bits, left, modulus):
    start = (-left) % modulus
    if start < len(bits):
        bits[start::modulus] = b"\0" * ((len(bits)-1-start)//modulus+1)


def completions(n):
    small, large, z, left, right = completion_window(n)
    bits = bytearray(b"\1") * (right-left+1)
    for p in small:
        mark(bits, left, p)
    rough = bits.count(1)
    for p in large:
        mark(bits, left, p)
    coprime = bits.count(1)
    for p in primes(isqrt(right)):
        if p > z:
            mark(bits, left, p*p)
    return dict(n=n, z=z, left=left, right=right, rough=rough, coprime=coprime,
                lower_bound=bits.count(1))


def sift_bound(n):
    """Inclusion and exclusion through 71, followed by the union bound."""
    small, large, z, left, right = completion_window(n)
    wheel = [p for p in small if p <= 71]
    other = [p for p in small if p > 71] + large
    density_num = prod(p-1 for p in wheel)
    density_den = prod(wheel)
    error = 1 << len(wheel)
    scale = 1 << 64
    # The reciprocal sum over p^2 with p > z is at most 1/z.
    rho = sum((scale+p-1)//p for p in other) + (scale+z-1)//z
    require(rho < scale)
    main = ((right-left+1)*density_num*(scale-rho))//(density_den*scale)
    lower = main - error*(1+len(other)+isqrt(right))
    require(lower > 0)
    return dict(n=n, z=z, left=left, right=right, lower_bound=lower,
                log2_floor=lower.bit_length()-1, wheel_end=wheel[-1])


def main():
    results = dict(
        exact_small=[tiny(n) for n in (1, 2, 3, 4)],
        empty=[empty(n) for n in (126, 128, 243, 245)],
        sieved_completions=[completions(n) for n in (127, 187, 244)],
        counted_completions=[sift_bound(n) for n in (395, 733)],
    )
    print(json.dumps(results, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
