#!/usr/bin/env python3
"""Exact finite tests for the dyadic incidence matrix. Python >= 3.10."""

from bisect import bisect_right
from fractions import Fraction as Q
from math import gcd, isqrt, lcm, prod
import json


def check(condition):
    if not condition:
        raise AssertionError("failed incidence check")


def sieve(limit):
    prime = bytearray([1]) * (limit + 1)
    prime[0:2] = b"\0\0"
    squarefree = bytearray([1]) * (limit + 1)
    squarefree[0] = 0
    for p in range(2, isqrt(limit) + 1):
        if not prime[p]:
            continue
        for n in range(p * p, limit + 1, p):
            prime[n] = 0
        for n in range(p * p, limit + 1, p * p):
            squarefree[n] = 0
    return [p for p in range(2, limit + 1) if prime[p]], squarefree


def axpy(v, c, w):
    for n, b in w.items():
        new = v.get(n, 0) + c * b
        if new:
            v[n] = new
        else:
            v.pop(n, None)


def first_failure(x):
    """Eliminate columns over Q and independently substitute the first relation."""
    _, sf = sieve(2 * x)
    rows = [n for n in range(x + 1, 2 * x + 1) if n % 2 and sf[n]]
    basis = {}
    for d in range(1, x + 1, 2):
        if not sf[d]:
            continue
        v = {n: Q(1) for n in range((x // d + 1) * d, 2 * x + 1, d)
             if n % 2 and sf[n]}
        rep = {d: Q(1)}
        while v:
            i = min(v)
            if i not in basis:
                break
            w, u = basis[i]
            k = -v[i] / w[i]
            axpy(v, k, w)
            axpy(rep, k, u)
        if v:
            basis[i] = (v, rep)
            continue
        scale = lcm(*(c.denominator for c in rep.values()))
        witness = {a: int(c * scale) for a, c in sorted(rep.items())}
        check(witness[d] == scale and all(c != 0 for c in witness.values()))
        check(len(basis) == sum(sf[a] for a in range(1, d, 2)))
        check(all(not sum(c for a, c in witness.items() if n % a == 0)
                  for n in rows))
        return dict(X=x, rows=len(rows), first_singular_D=d,
                    rank_at_D=len(basis), relation=witness)
    raise AssertionError("case needs a singular cutoff")


def full_rank_case(x, y, k, a, b):
    """A nonzero minor modulo two implies a nonzero integer minor."""
    primes, sf = sieve(2 * x)
    dmax = x // y
    check(1 <= dmax < y**k and b < a and a**k <= 2 * b**k)
    # Between primes the function pi(tx) - pi(x) cannot decrease.
    left = [y, *(p for p in primes if y < p <= x)]
    supply = min(bisect_right(primes, a * n // b) - bisect_right(primes, n)
                 for n in left)
    check(supply > 3 * k)
    rows = {n: i for i, n in enumerate(n for n in range(x + 1, 2 * x + 1)
                                      if n % 2 and sf[n])}
    columns = [d for d in range(1, dmax + 1, 2) if sf[d]]
    pivots = {}
    for d in columns:
        v = 0
        for n in range((x // d + 1) * d, 2 * x + 1, d):
            if n in rows:
                v |= 1 << rows[n]
        while v and v.bit_length() in pivots:
            v ^= pivots[v.bit_length()]
        check(v)
        pivots[v.bit_length()] = v
    check(len(pivots) == len(columns))
    return dict(X=x, D=dmax, Y=y, K=k, t=str(Q(a, b)), supply=supply,
                rows=len(rows), columns=len(columns), rank=len(pivots))


def is_prime(n):
    return n > 1 and all(n % k for k in range(2, isqrt(n) + 1))


def floor_between(lo, hi):
    n = lo.numerator // lo.denominator
    check(n <= lo <= hi < n + 1)
    return n


def obstruction(u):
    """Check a zero column for X=2^u using c=1/2 and delta=1/4."""
    x = 2**u
    # log(2) = 2 atanh(1/3). Ratio of consecutive terms < 1/9.
    term = lambda k: Q(2, (2*k + 1) * 3**(2*k + 1))
    low = sum(term(k) for k in range(40))
    high = low + term(40) * Q(9, 8)
    h, H = Q(u, 2) * low, Q(u, 2) * high
    start = floor_between(h, H)
    end = floor_between(Q(5, 2)*h, Q(5, 2)*H)
    limit = floor_between(x/H, x/h)
    r = prod(p for p in range(3, end + 1, 2)
             if is_prime(p) and (p*p <= end or p > start))
    q = next(p for p in range(limit // r, end, -1) if is_prime(p))
    d = r * q
    check(d <= limit and 5*h*d > 4*x and d % 2 and r % q)
    ms = [m for m in range(x // d + 1, 2*x // d + 1) if m % 2]
    check(ms and all(gcd(m, d) > 1 for m in ms))
    return dict(u=u, D=limit, r=r, q=q, zero_column=d, odd_multipliers=ms)


if __name__ == "__main__":
    small = [first_failure(2**j) for j in range(4, 14)]
    larger = [full_rank_case(*params) for params in
              [(65536, 200, 2, 7, 5), (131072, 350, 3, 5, 4), (262144, 520, 4, 19, 16)]]
    zeros = [obstruction(u) for u in (60, 70, 80, 90, 100, 120)]
    print(json.dumps(dict(first_failures=small, full_rank=larger, obstructions=zeros),
                     indent=2))
