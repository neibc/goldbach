#!/usr/bin/env python3
"""Construct rational optima using an integer tableau and exchange symmetry."""
from collections import Counter
from fractions import Fraction as Q
import json
from math import gcd, isqrt, prod

from verify import product_minimum, require


CASES = {
    1_978: [7],
    10_578: [13],
    16_314: [11],
    16_524: [11],
    22_350: [13],
    23_730: [19],
    27_360: [5, 7, 11, 13, 15],
    28_860: [17],
    31_740: [13],
    32_070: [19],
    34_200: [13],
    50_002: [5, 7, 11, 13, 15],
    500_002: [5, 7, 11, 13, 15],
    1_081_080: [17, 19, 23, 29, 31],
    2_097_152: [5, 7, 11, 13, 15],
}


def composite_flags(limit):
    flags = bytearray(limit+1)
    for p in range(2, isqrt(limit)+1):
        if not flags[p]:
            flags[p*p::p] = b"\1"*((limit-p*p)//p+1)
    for r in range(3, isqrt(limit)+1, 2):
        flags[r*r::r*r] = b"\0"*(limit//(r*r))
    return flags


def primorial(D):
    return prod(p for p in range(3, D+1, 2)
                if all(p % j for j in range(2, isqrt(p)+1)))


def masks(n, D, flags):
    # Count one orientation first and then reflect. A diagonal cannot be coprime.
    u = primorial(D)
    t = Counter()
    for x in range(((n+2)//3) | 1, n//2, 2):
        if flags[x] and flags[n-x] and gcd(x, n) == 1:
            a, b = gcd(x, u), gcd(n-x, u)
            t[a, b] += 1
            t[b, a] += 1
    return t


def lp(columns, rows, counts):
    """Solve max sum counts_i (rows u)_i subject to rows u <= 1, u free."""
    n = len(rows)
    k = len(columns)
    # Split u into u+ minus u- and start with slack variables basic.
    tab = [r + [-v for v in r] + [int(i == j) for j in range(n)] + [1]
           for i, r in enumerate(rows)]
    costs = [sum(m*x for m, x in zip(counts, col)) for col in zip(*rows)]
    tab.append([-v for v in costs] + costs + [0]*(n+1))
    basis = list(range(2*k, 2*k+n))
    scale = 1
    while True:
        c = next((j for j, v in enumerate(tab[-1][:-1]) if v < 0), None)
        if c is None:
            break
        i = min((j for j in range(n) if tab[j][c] > 0),
                key=lambda j: (Q(tab[j][-1], tab[j][c]), basis[j]))
        row = tab[i]
        pivot = row[c]
        for j, r in enumerate(tab):
            if j != i:
                temp = [pivot*x-r[c]*y for x, y in zip(r, row)]
                if any(z%scale for z in temp):
                    raise ArithmeticError("nonintegral pivot update")
                tab[j] = [z//scale for z in temp]
        basis[i] = c
        scale = pivot
    sol = {j: Q(tab[i][-1], scale) for i, j in enumerate(basis)}
    cost = sum(counts)-Q(tab[-1][-1], scale)
    primal = [sol.get(j+k, 0)-sol.get(j, 0) for j in range(k)]
    dual = [Q(z, scale) for z in tab[-1][2*k:-1]]
    require(all(v >= 0 for v in dual))
    require(sum(dual) + cost == sum(counts))
    return cost, primal, dual


def sparse(keys, values):
    return [[a, b, str(v)] for (a, b), v in zip(keys, values) if v]


def certificate(n, D, full):
    t = Counter()
    u = primorial(D)
    for (a, b), m in full.items():
        t[gcd(a, u), gcd(b, u)] += m
    orbits = sorted((a, b) for a, b in t if a <= b)
    counts = [t[a, b]*(1 if a == b else 2) for a, b in orbits]
    divisors = [d for d in range(1, D+1) if any(a % d == 0 for a, b in t)]
    columns = [(d, e) for d in divisors for e in divisors if d < e and gcd(d, e) == 1]
    rows = [[int(a % d == b % e == 0 or a % e == b % d == 0) for d, e in columns]
            for a, b in orbits]
    cost, coeff, loss = lp(columns, rows, counts)
    product, vertices = product_minimum(t, D, dict(zip(columns, coeff)), cost)
    masks_seen = {a for a, b in t}
    unseen = [(a, b) for a in masks_seen for b in masks_seen
              if a <= b and gcd(a, b) == 1 and (a, b) not in t]
    negative = sum(1+sum(v for (d, e), v in zip(columns, coeff)
                         if a % d == b % e == 0 or a % e == b % d == 0) < 0
                   for a, b in unseen)
    return dict(N=n, D=D, cc=sum(counts), rough=t[1, 1], orbits=len(orbits),
                unseen=len(unseen), negative_unseen=negative,
                optimum=str(cost), product=product, vertices=vertices,
                primal=sparse(columns, coeff), deficits=sparse(orbits, loss))


def main():
    flags = composite_flags(2*max(CASES)//3)
    certificates = []
    for n, cuts in CASES.items():
        full = masks(n, max(cuts), flags)
        for D in cuts:
            rec = certificate(n, D, full)
            lines = [f"    {json.dumps(k)}: {json.dumps(v)}" for k, v in rec.items()]
            certificates.append("  {\n" + ",\n".join(lines) + "\n  }")
    print("[\n" + ",\n".join(certificates) + "\n]")


if __name__ == "__main__":
    main()
