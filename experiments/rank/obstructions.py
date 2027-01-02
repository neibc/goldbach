#!/usr/bin/env python3
"""Cross-check the obstruction and the finite moment. Python 3.10 or newer."""

from bisect import bisect_right
from fractions import Fraction
import json
from math import gcd, isqrt, prod

from rank import check, sieve


def admissible(n):
    """Independent trial division for odd squarefree positive integers."""
    return n > 0 and n % 2 == 1 and all(
        n % (k * k) for k in range(3, isqrt(n) + 1, 2)
    )


def matrices():
    # x2 = 2 X. The lower endpoint is strict and the upper endpoint closed.
    primes, squarefree = sieve(768)
    totals = dict(matrices=0, columns=0, zeros=0, composite_witnesses=0)
    cases = []
    for x2 in range(4, 513):
        for a, b in [(5, 4), (3, 2), (2, 1), (3, 1)]:
            z = a * x2 // (2 * b)
            rows = [n for n in range(x2 // 2 + 1, z + 1)
                    if n % 2 and squarefree[n]]
            supports = {}
            totals["matrices"] += 1
            for d in range(1, x2 // 2 + 1, 2):
                check(bool(squarefree[d]) == admissible(d))
                if not squarefree[d]:
                    continue
                totals["columns"] += 1
                direct = [n for n in rows if n % d == 0]
                # X/d < m <= C X/d, tested without rounding X itself.
                lo = x2 // (2 * d)
                hi = (a * x2) // (2 * b * d)
                via_multipliers = [
                    m * d for m in range(lo + 1, hi + 1)
                    if admissible(m) and gcd(m, d) == 1
                ]
                check(direct == via_multipliers)
                forced = [p for p in primes if lo < p <= hi and p > 2]
                all_blocked = all(d % p == 0 for p in forced)
                if not direct:
                    check(all_blocked and lo >= 1)
                    totals["zeros"] += 1
                elif forced and all_blocked:
                    # A row can still be supplied by a composite multiplier.
                    check(all(n // d not in primes and n // d > 1 for n in direct))
                    totals["composite_witnesses"] += 1
                    if "first_composite" not in totals:
                        totals["first_composite"] = dict(
                            twice_X=x2, ratio=[a, b], d=d, primes=forced, rows=direct)
                if d <= 5:
                    supports[str(d)] = direct
            if (a, b) == (2, 1) and x2 in (20, 22):
                check(supports["3"] and supports["5"] and 15 in rows)
                check(supports["3"] == ([15] if x2 == 20 else [15, 21]))
                check(supports["5"] == [15] and 13 in rows)
                cases.append(dict(X=x2 // 2, D=5, rows=rows, supports=supports))
    return totals, cases


def moments():
    # Set exp(lambda*g(p)) = (p^+/p)^k. Check both the exact expansion
    # and the product upper bound, including nonsquarefree candidates d.
    primes, _ = sieve(256)
    count = strict = 0
    for y in [2, 3, 5, 8, 13, 32]:
        for k in [1, 2, 4]:
            for dmax in range(1, 129):
                weights = {
                    p: Fraction(primes[bisect_right(primes, p)], p) ** k
                    for p in primes if y < p <= dmax
                }
                direct = sum(prod(w for p, w in weights.items() if d % p == 0)
                             for d in range(1, dmax + 1))
                coeff = {1: Fraction(1)}
                for p, w in weights.items():
                    coeff.update({m*p: u * (w - 1) for m, u in coeff.items()
                                  if m*p <= dmax})
                expansion = sum(u * (dmax // m) for m, u in coeff.items())
                upper = dmax * prod(1 + (w - 1)/p for p, w in weights.items())
                check(direct == expansion <= upper)
                strict += int(expansion < upper)
                count += 1
    return dict(tests=count, strict=strict)


def main():
    counts, examples = matrices()
    print(json.dumps(dict(counts=counts, examples=examples, moments=moments()),
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
