"""The entire 1978 example with one table. No optimization package or input file."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
from math import factorial, gcd, isqrt


def require(condition):
    if not condition:
        raise ArithmeticError("1978 certificate failed")


def squarefree(n):
    return all(n % (d*d) for d in range(2, isqrt(n)+1))


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def mask(x, y):
    return gcd(x, factorial(7)), gcd(y, factorial(7))


def indicator(x, y, d, e):
    return int(x % d == 0 and y % e == 0)


def joint(x, y):
    singles = sum(int(x % p == 0) + int(y % p == 0) for p in (3, 5, 7))
    return 1 + Q(indicator(x, y, 5, 7) + indicator(x, y, 7, 5) - singles, 2)


def three(x, y):
    return int(x % 3 != 0 and y % 3 != 0)


def cheap(x, y):
    def factor(t):
        return 1 - int(t % 3 == 0) - int(t % 7 == 0)
    return factor(x)*factor(y)


def main():
    rows = [(x, 1978-x) for x in range(660, 1319)
            if x % 2 and gcd(x, 1978) == 1 and squarefree(x) and squarefree(1978-x)]
    sizes = Counter(("p" if prime(x) else "c")+("p" if prime(y) else "c") for x, y in rows)
    require(sizes == {"pp": 20, "pc": 55, "cp": 55, "cc": 72})
    cc = [(x, y) for x, y in rows if not prime(x) and not prime(y)]
    ordered = Counter(mask(x, y) for x, y in cc)
    require(all(ordered[b, a] == n for (a, b), n in ordered.items()))
    orbits = [(a, b) for a, b in sorted(ordered) if a <= b]
    counts = [ordered[a, b]*(1 if a == b else 2) for a, b in orbits]
    require(counts == [6, 12, 4, 4, 6, 2, 4, 18, 10, 2, 2, 2])
    extra = [(x, y) for x, y in rows if mask(x, y) not in ordered]
    require(extra == [(823, 1155), (1155, 823)])
    require(mask(*extra[0]) == (1, 105))
    require(min(joint(*r) for r in cc) == 0)
    require(all(joint(*r) == Q(-1, 2) for r in extra))
    require(all(three(*r) == 0 for r in extra))

    def sums(table):
        X = sum(table(x, 1) for x, y in rows if prime(y))
        Y = sum(table(1, y) for x, y in rows if prime(x))
        Z = sum(table(x, y) for x, y in rows)
        cost = sum(table(*r) for r in cc)
        require(X + Y - Z == sizes["pp"] - cost)
        return list(map(str, (X, Y, Z, cost, X+Y-Z)))

    require(sums(joint) == ["93/2", "93/2", "90", "17", "3"])
    require(sums(three) == ["45", "45", "90", "20", "0"])
    require(Counter(cheap(*r) for r in cc) == {1: 10, 0: 58, -1: 4})

    # Check the two exact linear identities of Section 2 on each basis element.
    # In particular there is no symmetry assumption on the array.
    duals = [(Q(2), [0, 4, 0, 0, 12, 4, 4, 16, 12, 2, 4, 0], 14),
             (Q(11, 4), [Q(n, 2) for n in (0, 0, 0, 0, 29, 11, 6, 29, 23, 0, 11, 1)], 17)]
    for d, e in product(range(1, 8), repeat=2):
        def q(a, b):
            return indicator(a, b, d, e) + indicator(b, a, d, e)

        total = sum(indicator(x, y, d, e) for x, y in cc)
        unit = int(d == e == 1)
        require(2*total == 34*unit + 15*q(1, 15) + 5*q(1, 21) + 3*q(1, 35)
                + 14*q(3, 5) + 12*q(3, 7) + 6*q(5, 21))
        require(total == 20*unit + 6*q(1, 15) + q(1, 21) + 3*q(1, 105)
                + 7*q(3, 5) + 6*q(3, 7) + 3*q(5, 21))

        # A replacement weight is uniform within an orbit of ordered rows.
        for cap, masses, removed in duals:
            require(len(masses) == len(orbits))
            require(all(0 <= m <= cap*n for m, n in zip(masses, counts)))
            weights = {r: Q(m, n) for r, m, n in zip(orbits, masses, counts)}
            moment = sum(weights[tuple(sorted(mask(x, y)))]*indicator(x, y, d, e)
                         for x, y in cc)
            require(moment == total - removed*unit)

    # Coordinates are doubled. The paper proves the reduction to these four points.
    for p, q in ((3, 5), (3, 7), (5, 7)):
        require((1, p) in ordered and (1, q) in ordered and (1, p*q) in ordered)
    vertices = [(2, 0, 0), (0, 2, 0), (0, 0, 2), (1, 1, 1)]

    def factor(v, x):
        val = 2 - sum(u for u, p in zip(v, (3, 5, 7)) if x % p == 0)
        require(val >= 0)
        return val

    matrix = [[sum(factor(v, x)*factor(w, y) for x, y in cc) for w in vertices]
              for v in vertices]
    require(matrix == [[80, 148, 156, 100], [148, 136, 172, 122],
                       [156, 172, 184, 138], [100, 122, 138, 94]])
    print(json.dumps(dict(N=1978, cutoff=7, tables=1, rows=len(rows), counts=dict(sizes),
                          orbits=orbits, orbit_counts=counts, extra_rows=extra,
                          columns=["X", "Y", "Z", "cost", "X+Y-Z"],
                          joint=sums(joint), product=sums(three), product_cost_times_four=matrix,
                          replacement_masses={str(k): list(map(str, w)) for k, w, _ in duals},
                          before_penalty=sums(cheap)), indent=2))


if __name__ == "__main__":
    main()
