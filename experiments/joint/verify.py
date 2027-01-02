#!/usr/bin/env python3
"""Replay exact certificates for ordered pairs of coprime squarefree composites."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
import json
from math import factorial, gcd
from pathlib import Path


def require(test):
    if not test:
        raise ArithmeticError("certificate check failed")


def factor_counts(limit):
    # On odd integers, count distinct prime divisors and flag repeated factors.
    require(0 < limit < 2**64)
    f = bytearray(limit+1)
    for p in range(3, limit+1, 2):
        if f[p] == 0:
            for j in range(p, limit+1, 2*p):
                f[j] += 1
            for j in range(p*p, limit+1, 2*p*p):
                f[j] = 64
    return f


def ordered_masks(n, f, bound):
    # Each coordinate is squarefree. Its gcd with bound! stores the small primes.
    t = factorial(bound)
    out = Counter()
    for x in range((n+2)//3, 2*n//3+1):
        y = n-x
        if 2 <= f[x] < 64 and 2 <= f[y] < 64 and gcd(x, y) == 1:
            out[gcd(x, t), gcd(y, t)] += 1
    return out


def intersection(rows):
    # Solve 1 + row . a = 0 for a square system. Discard singular systems.
    m = [[1] + row for row in rows]
    for j in range(1, len(m)+1):
        i = next((i for i in range(j-1, len(m)) if m[i][j]), None)
        if i is None:
            return None
        m[j-1], m[i] = m[i], m[j-1]
        p = m[j-1]
        for i, r in enumerate(m):
            if i != j-1 and r[j]:
                m[i] = [p[j]*x-r[j]*y for x, y in zip(r, p)]
    return tuple(Q(-r[0], r[i]) for i, r in enumerate(m, 1))


def product_minimum(t, D, c, optimum):
    # A single product attaining the unrestricted optimum proves equality.
    masks = sorted({a for a, b in t})
    divisors = [d for d in range(2, D+1) if any(a % d == 0 for a in masks)]
    rows = [[int(a % d == 0) for d in divisors] for a in masks]

    def values(coeff):
        return {a: 1+sum(v for i, v in zip(row, coeff) if i)
                for a, row in zip(masks, rows)}

    def cost(f, g):
        return sum(m*f[a]*g[b] for (a, b), m in t.items())

    f = values([c.get((1, d), 0) for d in divisors])
    if min(f.values()) >= 0 and cost(f, f) == optimum:
        return str(optimum), 0

    # Otherwise the cases here force separate nonnegativity on every mask.
    require(all((a, 1) in t and (1, a) in t for a in masks))
    require(all(d in masks for d in divisors))  # triangular full-rank minor
    vertices = {}
    for active in combinations(rows[1:], len(divisors)):
        v = intersection(active)
        if v is not None and v not in vertices:
            f = values(v)
            if min(f.values()) >= 0:
                vertices[v] = f
    require(vertices)
    best = min(cost(f, g) for f in vertices.values() for g in vertices.values())
    require(best >= optimum)
    return str(best), len(vertices)


def read_sparse(rows):
    out = {(d, e): Q(v) for d, e, v in rows}
    require(len(out) == len(rows))
    return out


def check(case, t):
    D = case["D"]
    require(all(t[a, b] == t[b, a] > 0 and gcd(a, b) == 1 for a, b in t))
    require(sum(t.values()) == case["cc"] and t[1, 1] == case["rough"])
    require(len({tuple(sorted(k)) for k in t}) == case["orbits"])
    c = read_sparse(case["primal"])
    require(all(1 <= d < e <= D for d, e in c))
    deficits = read_sparse(case["deficits"])
    require(all(a <= b and (a, b) in t and v >= 0 for (a, b), v in deficits.items()))
    def value(a, b):
        return 1 + sum(v*((a % d == b % e == 0) + (a % e == b % d == 0))
                       for (d, e), v in c.items())

    masks = sorted({a for a, b in t})
    missing = [value(a, b) for a in masks for b in masks
               if a <= b and gcd(a, b) == 1 and (b, a) not in t]
    require(case["unseen"] == len(missing))
    require(case["negative_unseen"] == sum(z < 0 for z in missing))
    primal = Q(0)
    weights = {}
    for (a, b), m in t.items():
        p = value(a, b)
        require(p >= 0)
        primal += m*p
        loss = deficits.get(tuple(sorted((a, b))), Q(0))
        weights[a, b] = m-loss/(1 if a == b else 2)
        require(weights[a, b] <= m and p*loss == 0)
    for d in range(1, D+1):
        for e in range(1, D+1):
            if (d, e) != (1, 1):
                require(sum(v for (a, b), v in weights.items()
                            if a % d == b % e == 0) == 0)
    require(primal == Q(case["optimum"]) == sum(weights.values()))
    require(product_minimum(t, D, c, primal) == (case["product"], case["vertices"]))


def main():
    cases = json.loads(Path(__file__).with_name("certificates.json").read_text())
    require(cases and len({(r["N"], r["D"]) for r in cases}) == len(cases))
    f = factor_counts(2*max(r["N"] for r in cases)//3)
    for n in sorted({r["N"] for r in cases}):
        group = [r for r in cases if r["N"] == n]
        require(n >= 4 and n % 2 == 0 and all(r["D"] >= 1 for r in group))
        full = ordered_masks(n, f, max(r["D"] for r in group))
        for case in group:
            t = Counter()
            u = factorial(case["D"])
            for (a, b), m in full.items():
                t[gcd(a, u), gcd(b, u)] += m
            check(case, t)
            print(*(case[s] for s in ("N", "D", "cc", "rough", "optimum", "product")))
    gains = sum(Q(r["product"]) > Q(r["optimum"]) for r in cases)
    print(f"Verified {len(cases)} cases, {gains} strict product gaps.")


if __name__ == "__main__":
    main()
