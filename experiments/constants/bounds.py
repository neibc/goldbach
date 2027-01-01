#!/usr/bin/env python3
"""Exact checks for constants and small instances of the grid bound."""

from fractions import Fraction as Q
from math import ceil, cos, pi, prod
import json


def check(value):
    if not value:
        raise AssertionError("bound check failed")


def constants():
    a, b = Q(1, 14), Q(10001, 10000)
    denom = 1 - Q(101, 100)*a - 5*a - b*a
    check(denom > Q(499, 1000))
    xmax = b / (2 * (1 - Q(601, 100)*a - 2*b*a*a))
    check(xmax < Q(9, 10))
    check(2*b*a/denom < Q(3, 10))
    for kap, x in [(Q(3, 4), Q(3, 10)), (Q(8, 9), Q(9, 10))]:
        check(kap * (Q(1, 3) - 19*x/90 + 7*x*x/300) > Q(7, 50))
    # The two chords on [2, 5/2] and a lower bound for log(2).
    for x, y in [(Q(0), Q(1, 2)), (Q(1, 4), Q(54, 100)), (Q(1, 2), Q(56, 100))]:
        check((2 + 3*x)/(2+x)**2 >= y)
    log2 = sum(Q(2, (2*k+1)*3**(2*k+1)) for k in range(4))
    check(log2 > Q(693, 1000))
    check(1 + log2 - 3*Q(56, 100) - Q(1, 80) > 0)
    retained = 1 - b*b/2 + Q(7, 50)*(Q(1, 8)-2*a*a) - Q(1, 256)
    check(retained > Q(511, 1000))
    c = Q(511, 1000)*Q(56, 100)/2
    check(c - Q(1, 7) == Q(39, 175000))
    return dict(retained=retained, combined=c, margin=c-Q(1, 7))


def dual_bound(nodes, k):
    # The signs of the difference coefficients solve the relaxation
    # imposing 0 <= H(i) <= 1 only at the displayed interpolation nodes.
    weights = [int(i == 0) - Q(prod(k-j for j in nodes if i != j),
                               prod(i-j for j in nodes if i != j)) for i in nodes]
    check(sum(weights) == 0)
    # Check the linear identity on all monomials spanning the space.
    for r in range(1, len(nodes)):
        check(sum(i**r*w for i, w in zip(nodes, weights)) == -(k**r))
    return sum(w for w in weights if w > 0)


def grid(d):
    trials = 0
    largest = Q(0)
    tight = None
    xmax = Q(3, 10) if d == 2 else Q(9, 10)
    for mult in (xmax, Q(1, 4), Q(1, 8), Q(1, 16)):
        ell = ceil(d*d / mult)
        x = Q(d*d, ell)
        rate = x - (Q(7, 50)*x*x if d > 1 else 0)
        # Float only proposes integers. The certificate uses exact arithmetic.
        nodes = [round(ell*(1-cos(pi*j/d))/2) for j in range(d+1)]
        check(len(set(nodes)) == d+1 and nodes[0] == 0 and nodes[-1] == ell)
        for k in range(1, ell+1):
            if rate*k >= 1:
                break
            bound = dual_bound(nodes, k)
            check(bound <= k*rate)
            trials += 1
            if bound/(k*rate) > largest:
                largest = bound/(k*rate)
                tight = dict(ell=ell, k=k, certificate=bound, target=k*rate)
    return dict(d=d, trials=trials, closest=tight)


if __name__ == "__main__":
    entries = [grid(d) for d in range(1, 33)]
    print(json.dumps(dict(constants=constants(), trials=sum(i["trials"] for i in entries),
                          grid=entries), indent=2, default=str))
