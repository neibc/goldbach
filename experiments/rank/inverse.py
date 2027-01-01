#!/usr/bin/env python3
"""Build and check integer left inverses for odd squarefree incidence rows.

Run from this directory with Python 3.10 or later. Only integer arithmetic
is used. The successor test here is sufficient, not necessary.
"""

from bisect import bisect_right
from collections import defaultdict
from functools import cache
from math import prod
import json

from rank import check, sieve


def add_to(row, index, value):
    row[index] = row.get(index, 0) + value
    if row[index] == 0:
        del row[index]


def norm(row):
    return sum(abs(a) for a in row.values())


def expand(r, large, p, successor):
    """Undo the successive slices. x is restored in increasing order."""
    rows = {frozenset((p,)): 1}
    for x in sorted(large):
        y = successor(x)
        new = {}
        for v, w in rows.items():
            if x not in v:
                add_to(new, v | {x}, w)
            if y not in v:
                add_to(new, v | {y}, w if x in v else -w)
        rows = new
    result = {r * prod(v): value for v, value in rows.items()}
    check(len(result) == len(rows) and 1 <= norm(result) <= 2**len(large))
    return result


def test(x, z, y, limit):
    check(2 <= y and 1 <= limit <= x < z)
    primes, sf = sieve(2*z)

    def successor(n):
        return primes[bisect_right(primes, n)]

    @cache
    def factors(n):
        answer = []
        rest = n
        for p in primes:
            if p*p > rest:
                break
            if rest % p == 0:
                answer.append(p)
                rest //= p
        if rest > 1:
            answer.append(rest)
        check(prod(answer) == n and len(set(answer)) == len(answer))
        return tuple(answer)

    columns = {}
    failures = []
    for d in range(1, limit + 1, 2):
        if not sf[d]:
            continue
        large = [p for p in factors(d) if p > y]
        r = d // prod(large)
        raised = r * prod(successor(p) for p in large)
        p = successor(max(y, x // d))
        if raised*p > z:
            failures.append(d)
            continue
        check(x < d*p <= raised*p <= z)
        columns[d] = (r, large, p)

    def order(d):
        r, large, _ = columns[d]
        return r, len(large), tuple(-a for a in reversed(large))

    @cache
    def supported(n):
        check(x < n <= z and n % 2 and sf[n])
        divisors = [1]
        for p in factors(n):
            divisors += [p*d for d in divisors if p*d <= limit]
        return [d for d in divisors if d in columns]

    def action(row):
        out = {}
        for n, w in row.items():
            for d in supported(n):
                add_to(out, d, w)
        return out

    inverse = {}
    counts = defaultdict(int)
    max_before = 0
    repeat = 0
    for d in sorted(columns, key=order):
        r, large, p = columns[d]
        counts[len(large)] += 1
        repeat += int(p in large)
        row = expand(r, large, p, successor)
        max_before = max(max_before, norm(row))
        result = action(row)
        check(result.pop(d) == 1)
        for e, k in result.items():
            check(e in inverse and order(e) < order(d))
            for n, w in inverse[e].items():
                add_to(row, n, -k*w)
        check(action(row) == {d: 1})
        inverse[d] = row

    # A second calculation reads only the original divisibility predicate.
    if limit <= 800:
        for d, row in inverse.items():
            for e in columns:
                check(sum(w for n, w in row.items() if n % e == 0) == (d == e))

    result = dict(X=x, Z=z, Y=y, D=limit, total_columns=len(columns)+len(failures),
                  accepted=len(columns), missed_by_test=len(failures),
                  first_missed=min(failures, default=None),
                  accepted_by_large_factor_count=dict(sorted(counts.items())),
                  repeated_final_prime=repeat, max_norm_triangular=max_before,
                  max_norm_inverse=max(map(norm, inverse.values())),
                  used_rows=len({n for row in inverse.values() for n in row}))
    if limit <= 16:
        result["inverse"] = inverse
    return result


if __name__ == "__main__":
    cases = [(24, 48, 3, 5), (64, 128, 3, 21), (256, 512, 6, 65),
             (4096, 8192, 16, 500), (65536, 131072, 80, 800),
             (65536, 131072, 22, 3000), (2**18, 2**19, 52, 5000),
             (2**17, 3*2**17, 19, 6500), (2**18, 3*2**17, 38, 6500),
             (2**18, 4*2**18, 6, 17100)]
    print(json.dumps([test(*params) for params in cases], indent=2))
