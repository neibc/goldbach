"""A finite, exact check of block rounding with artificial color probabilities."""

from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import product
import json
from math import comb, gcd, isqrt, lcm, prod
from typing import NamedTuple

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

TARGETS = (18, 28, 29, 37, 43, 50, 56, 68, 69, 76)
MULTIPLIERS = (1, 2, 3, 5)
BLOCKS = (16, 32, 64)
K, R, DEN = 3, 2, 12
DEGREE = 2 * R
SCALE = DEN**2
A_COLORS = ("A1", "A2", "A3")
OPTIONS = ("empty", "B") + A_COLORS
FIELDS = ("T",) + A_COLORS + ("P",)
MASKS = ("one", "prime_u", "mu_u", "lambda_u", "mu_au", "lambda_au")
# Entries follow OPTIONS. Every other site has a deterministic color.
WEIGHTS = {
    10: (1, 1, 6, 2, 2),
    14: (1, 1, 1, 8, 1),
    15: (2, 6, 1, 1, 2),
    21: (1, 1, 1, 1, 8),
    22: (7, 2, 1, 1, 1),
    26: (1, 1, 3, 5, 2),
    33: (1, 8, 1, 1, 1),
    35: (1, 8, 1, 1, 1),
    55: (1, 1, 8, 1, 1),
}


def factors(n):
    """List prime factors with multiplicity."""
    result = []
    d = 2
    while d * d <= n:
        while n % d == 0:
            result.append(d)
            n //= d
        d += 1
    if n > 1:
        result.append(n)
    return result


DOMAIN = range(1, max(TARGETS))
FACTORS = {n: factors(n) for n in DOMAIN}
PRIMES = {n for n in DOMAIN if FACTORS[n] == [n]}
LIOUVILLE = {n: (-1) ** len(FACTORS[n]) for n in DOMAIN}
MU = {n: LIOUVILLE[n] if len(set(FACTORS[n])) == len(FACTORS[n]) else 0
      for n in DOMAIN}


def validate_data():
    assert len(A_COLORS) == K
    for n in DOMAIN:
        divisors = [d for d in range(1, n + 1) if n % d == 0]
        assert (n in PRIMES) == (len(divisors) == 2)
        assert sum(MU[d] for d in divisors) == (n == 1)
        assert sum(LIOUVILLE[d] for d in divisors) == (isqrt(n) ** 2 == n)
    for n, weights in WEIGHTS.items():
        assert n > 1 and n not in PRIMES and MU[n] != 0
        assert len(weights) == len(OPTIONS) and min(weights) > 0
        assert sum(weights) == DEN
        assert sum(y // 2 < n <= y for y in BLOCKS) == 1
    assert max(TARGETS) <= min(BLOCKS)**2


def bits(color):
    return tuple(int(color == f or f == "T" and color in ("P", "B"))
                 for f in FIELDS)


PURE = {c: tuple(DEN * v for v in bits(c)) for c in OPTIONS + ("P",)}


def initial_state():
    # Site 0 is a constant used only as the second factor of a row test.
    state = {0: (DEN,) * len(FIELDS)}
    for n in DOMAIN:
        if n in WEIGHTS:
            state[n] = tuple(sum(a * bits(c)[i] for a, c in zip(WEIGHTS[n], OPTIONS))
                             for i in range(len(FIELDS)))
        else:
            state[n] = PURE["P" if n in PRIMES else "empty"]
    return state


class Test(NamedTuple):
    name: str
    left: int
    right: int
    terms: tuple  # (n, m, multiplier), with m = 0 for a row


def generate_tests():
    for N in TARGETS:
        for a in MULTIPLIERS:
            limit = (N - 1) // a
            for lo in (1, limit // 2 + 1):
                rows = [[] for _ in MASKS]
                for u in range(lo, limit + 1):
                    if gcd(a * u, N) != 1:
                        continue
                    fs = (1, int(u in PRIMES), MU[u], LIOUVILLE[u],
                          MU[a * u], LIOUVILLE[a * u])
                    for row, f in zip(rows, fs):
                        row.append((N - a * u, 0, f))
                for mask, row in zip(MASKS, rows):
                    for i, field in enumerate(FIELDS[:-1]):
                        yield Test(f"row/{N}/{a}/{lo}-{limit}/{mask}/{field}",
                                   i, 0, tuple(row))
        for hi in (N - 1, N // 2):
            pairs = tuple((n, N - n, 1) for n in range(1, hi + 1) if gcd(n, N) == 1)
            for i, left in enumerate(FIELDS):
                for j, right in enumerate(FIELDS):
                    yield Test(f"pair/{N}/1-{hi}/{left}/{right}", i, j, pairs)


def ordered_total(test, state):
    """Original ordered sum in integer units of 1 / SCALE."""
    return sum(f * state[n][test.left] * state[m][test.right]
               for n, m, f in test.terms)


class Atom(NamedTuple):
    sites: tuple
    values: tuple  # Lexicographic order of all local color assignments.


def atoms(test, state, active):
    """Group the two orientations before applying independence."""
    groups = defaultdict(list)
    for n, m, f in test.terms:
        if n in active or m in active:
            groups[min(n, m), max(n, m)].append((n, m, f))
    result, seen = [], set()
    for edge, terms in groups.items():
        sites = tuple(n for n in edge if n in active)
        assert 1 <= len(terms) <= 2 and edge[0] != edge[1]
        assert not seen.intersection(sites)
        seen.update(sites)
        before = sum(f * state[n][test.left] * state[m][test.right] for n, m, f in terms)
        values, mean = [], 0
        for colors in product(range(len(OPTIONS)), repeat=len(sites)):
            update = {n: PURE[OPTIONS[i]] for n, i in zip(sites, colors)}
            total = sum(f * update.get(n, state[n])[test.left]
                        * update.get(m, state[m])[test.right] for n, m, f in terms)
            delta = total - before
            assert abs(delta) <= 2 * SCALE
            mean += delta * prod(WEIGHTS[n][i] for n, i in zip(sites, colors))
            values.append(delta)
        assert mean == 0
        if any(values):
            result.append(Atom(sites, tuple(values)))
    return tuple(result)


def distribution_moments(atom, fixed):
    """Unnormalized local moments through degree 2r, including total mass."""
    free_or_fixed = [(fixed[n],) if n in fixed else range(len(OPTIONS))
                     for n in atom.sites]
    out = [0] * (DEGREE + 1)
    for colors in product(*free_or_fixed):
        index, weight = 0, 1
        for n, i in zip(atom.sites, colors):
            index = index * len(OPTIONS) + i
            if n not in fixed:
                weight *= WEIGHTS[n][i]
        value = atom.values[index]
        for j in range(DEGREE + 1):
            out[j] += weight * value**j
    return out


def conditional_potential(compiled, fixed):
    """Convolve moments within each test. Different tests may be dependent."""
    @cache
    def local(atom):
        return distribution_moments(atom, fixed)

    answer = Fraction()
    for group, count in compiled.items():
        if not group:
            continue
        moments = [1] + [0] * DEGREE
        for atom in group:
            other = local(atom)
            moments = [sum(comb(j, h) * moments[h] * other[j - h]
                           for h in range(j + 1)) for j in range(DEGREE + 1)]
        answer += Fraction(count * moments[-1],
                           moments[0] * SCALE**DEGREE * len(group)**R)
    return answer


def exhaustive(tests, state, active, groups):
    """Enumerate full assignments using ordered sums, without moment recurrence."""
    before = [ordered_total(test, state) for test in tests]
    # Independent count of M. Each row site occurs once. Each pair product
    # is nonnegative and vanishes if all its active sites are set to empty.
    # Hence an affected edge varies iff some affected term starts nonzero.
    sizes = [len({(min(n, m), max(n, m)) for n, m, f in t.terms
                  if (n in active or m in active) and f
                  and state[n][t.left] and state[m][t.right]}) for t in tests]
    assert sizes == [len(group) for group in groups]
    size = len(active)
    common = lcm(*range(1, size + 1))**R
    mass, weighted = Counter(), Counter()
    means = [0] * len(tests)
    for colors in product(range(len(OPTIONS)), repeat=size):
        choice = dict(zip(active, colors))
        weight = prod(WEIGHTS[n][i] for n, i in choice.items())
        after = state | {n: PURE[OPTIONS[i]] for n, i in choice.items()}
        numerator = 0
        for j, (test, group) in enumerate(zip(tests, groups)):
            delta = ordered_total(test, after) - before[j]
            means[j] += delta * weight
            # Check every ordered change against its grouped representation.
            grouped = 0
            for sites, values in group:
                index = 0
                for n in sites:
                    index = index * len(OPTIONS) + choice[n]
                grouped += values[index]
            assert delta == grouped
            if sizes[j]:
                numerator += delta**DEGREE * (common // sizes[j]**R)
        for length in range(size + 1):
            prefix = colors[:length]
            mass[prefix] += weight
            weighted[prefix] += numerator * weight
    assert mass[()] == DEN**size and not any(means)
    return {key: Fraction(weighted[key], mass[key] * common * SCALE**DEGREE)
            for key in mass}


def round_block(y, tests, state, chosen):
    active = tuple(sorted(n for n in WEIGHTS if y // 2 < n <= y))
    groups = [atoms(test, state, active) for test in tests]
    compressed = Counter(groups)
    phi = {key: conditional_potential(compressed, dict(zip(active, key)))
           for length in range(len(active) + 1)
           for key in product(range(len(OPTIONS)), repeat=length)}
    assert phi == exhaustive(tests, state, active, groups)
    # Verify the averaging identity even on branches the algorithm never takes.
    for key, value in phi.items():
        if len(key) < len(active):
            n = active[len(key)]
            assert DEN * value == sum(WEIGHTS[n][i] * phi[key + (i,)]
                                      for i in range(len(OPTIONS)))

    prefix, steps = (), []
    for n in active:
        candidates = [phi[prefix + (i,)] for i in range(len(OPTIONS))]
        i = min(range(len(OPTIONS)), key=candidates.__getitem__)
        assert candidates[i] <= phi[prefix]
        chosen[n] = OPTIONS[i]
        steps.append({"n": n, "before": str(phi[prefix]),
                      "conditional": dict(zip(OPTIONS, map(str, candidates))),
                      "choice": chosen[n], "after": str(candidates[i]),
                      "after_over_before": str(candidates[i] / phi[prefix])
                      if phi[prefix] else None})
        prefix += (i,)
    after = state | {n: PURE[chosen[n]] for n in active}
    changes = [ordered_total(t, after) - ordered_total(t, state) for t in tests]
    terms = [Fraction(d**DEGREE, SCALE**DEGREE * len(g)**R)
             for d, g in zip(changes, groups) if g]
    assert sum(terms) == phi[prefix] <= phi[()]
    info = {
        "Y": y, "sites": active, "complete_assignments": len(OPTIONS)**len(active),
        "prefixes_verified": len(phi), "test_count_by_M": dict(Counter(map(len, groups))),
        "nonconstant_atoms": sum(map(len, groups)),
        "two_random_sites_in_one_atom": sum(len(atom.sites) == 2
                                             for group in groups for atom in group),
        "initial_expected_potential": str(phi[()]), "steps": steps,
        "realized_potential": str(phi[prefix]), "largest_summand": str(max(terms)),
    }
    return after, changes, info


def cell_check(N, hi, labels, weighted):
    """Check the eight input cells and each signed residual on the final sets."""
    pairs = [(n, N - n) for n in range(1, hi + 1) if gcd(n, N - n) == 1]
    colors = {c: {n for n in DOMAIN if labels[n] == c} for c in OPTIONS + ("P",)}
    colors["T"] = colors["P"] | colors["B"]
    colors["D"] = set().union(*(colors[c] for c in A_COLORS))
    colors["U"] = colors["D"] | colors["B"]
    assert colors["D"].isdisjoint(colors["T"])

    def indicator(field, n):
        if field == "W":
            return int(n in colors["D"]) - int(n in colors["B"])
        return int(n in colors[field])

    def cell(x, y):
        return sum((Fraction(n, N) if weighted else 1)
                   * indicator(x, n) * indicator(y, m) for n, m in pairs)

    for field in FIELDS + ("D", "B"):
        assert cell("D", field) == sum(cell(c, field) for c in A_COLORS)
        assert cell(field, "D") == sum(cell(field, c) for c in A_COLORS)
    names = ("TT", "TD", "DT", "DD", "TP", "PT", "DP", "PD")
    actual = {xy: cell(*xy) for xy in names}
    # A synthetic reference, unrelated to any asymptotic main term.
    M = Fraction(1, 3)
    s = {"P": 1, "D": K, "T": K}
    error = {x + y: actual[x + y] - s[x] * s[y] * M for x, y in names}
    E = max(map(abs, error.values()))
    R0 = cell("P", "P")
    bb = error["TT"] - error["TP"] - error["PT"]
    db = error["DT"] - error["DP"]
    bd = error["TD"] - error["PD"]
    ww = error["DD"] - db - bd + bb
    uu = error["DD"] + db + bd + bb
    assert cell("B", "B") == K * (K - 2) * M + R0 + bb and abs(bb) <= 3 * E
    assert cell("D", "B") == K * (K - 1) * M + db and abs(db) <= 2 * E
    assert cell("B", "D") == K * (K - 1) * M + bd and abs(bd) <= 2 * E
    assert cell("W", "W") == R0 + ww and abs(ww) <= 8 * E
    assert cell("U", "U") == 4 * K * (K - 1) * M + R0 + uu and abs(uu) <= 8 * E
    return {
        "N": N, "n_interval": [1, hi], "pair_weight": "n/N" if weighted else "1",
        "M_reference": str(M), "R_prime_pairs": str(R0), "max_error": str(E),
        "cells": {xy: str(value) for xy, value in actual.items()},
        "errors": {xy: str(value) for xy, value in error.items()},
        "derived": {xy: str(cell(*xy)) for xy in ("BB", "DB", "BD", "WW", "UU")},
        "residuals": dict(zip(("BB", "DB", "BD", "WW", "UU"),
                              map(str, (bb, db, bd, ww, uu)))),
    }


def shared_edge(tests, state):
    """Compare the exact second and fourth moments of one and two orders."""
    active = tuple(n for n in WEIGHTS if 32 < n <= 64)

    def orientation(hi):
        test = next(t for t in tests if t.name == f"pair/68/1-{hi}/T/T")
        return next(a for a in atoms(test, state, active) if a.sites == (33, 35))

    half, full = orientation(34), orientation(67)
    assert full.values == tuple(2 * v for v in half.values)
    q = Fraction(WEIGHTS[33][1] * WEIGHTS[35][1], DEN**2)
    variance = []
    for scale, atom in enumerate((half, full), start=1):
        moment = distribution_moments(atom, {})
        variance.append(Fraction(moment[2], moment[0] * SCALE**2))
        assert variance[-1] == scale**2 * q * (1 - q)
        fourth = Fraction(moment[4], moment[0] * SCALE**4)
        assert fourth == scale**4 * (q * (1 - q)**4 + (1 - q) * q**4)
    assert variance[1] != 2 * variance[0]
    return {"N": 68, "orders": [[33, 35], [35, 33]], "field": "TT",
            "single_product_mean": str(q), "single_variance": str(variance[0]),
            "grouped_variance": str(variance[1]),
            "incorrect_independent_variance": str(2 * variance[0])}


def main():
    validate_data()
    tests = list(generate_tests())
    assert len(set(t.name for t in tests)) == len(tests)
    initial = state = initial_state()
    steps, increments, chosen = [], [], {}
    for y in BLOCKS:
        if y == 64:
            edge = shared_edge(tests, state)
        state, changes, report = round_block(y, tests, state, chosen)
        steps.append(report)
        increments.append(changes)

    labels = {n: chosen.get(n, "P" if n in PRIMES else "empty") for n in DOMAIN}
    assert all(state[n] == PURE[labels[n]] for n in DOMAIN)
    assert set(chosen.values()) == set(OPTIONS)
    assert {n for n in DOMAIN if labels[n] == "P"} == PRIMES
    examples = {}
    changed_in_multiple_blocks = 0
    for j, test in enumerate(tests):
        start = ordered_total(test, initial)
        finish = ordered_total(test, state)
        changes = [block[j] for block in increments]
        assert finish - start == sum(changes)
        if sum(x != 0 for x in changes) >= 2:
            changed_in_multiple_blocks += 1
            if test.name in ("row/68/1/1-67/prime_u/T", "pair/76/1-75/A3/A1"):
                examples[test.name.split("/")[0]] = {
                    "test": test.name, "start": str(Fraction(start, SCALE)),
                    "changes": [str(Fraction(d, SCALE)) for d in changes],
                    "finish": str(Fraction(finish, SCALE)),
                }
    assert len(examples) == 2
    tables = [cell_check(N, hi, labels, weighted) for N in TARGETS
              for hi in (N - 1, N // 2) for weighted in (False, True)]
    demo = [t for t in tables if t["N"] == 68 and t["n_interval"] == [1, 67]]
    demo += [t for t in tables if t["N"] in (43, 76) and t["pair_weight"] == "n/N"
             and t["n_interval"] == [1, t["N"] - 1]]
    assert demo[0]["derived"]["BB"] == "2"
    assert all(any(t["cells"][xy] != "0" for t in demo) for xy in demo[0]["cells"])
    assert any(t["derived"]["DB"] != t["derived"]["BD"] for t in demo)
    assert any(Fraction(t["derived"]["WW"]) < 0 for t in demo)
    return {
        "scope": "Finite synthetic probabilities and selected tests only",
        "parameters": {"targets": TARGETS, "multipliers": MULTIPLIERS, "masks": MASKS,
                       "fields": FIELDS, "k": K, "r": R, "color_order": OPTIONS,
                       "denominator": DEN, "numerators": WEIGHTS},
        "test_counts": dict(Counter(t.name.split("/")[0] for t in tests)),
        "ordered_changes_compared": sum(b["complete_assignments"] for b in steps)
                                    * len(tests),
        "blocks": steps,
        "telescoping": {"verified": len(tests), "changed_in_multiple_blocks":
                        changed_in_multiple_blocks, "examples": examples},
        "shared_edge": edge,
        "final_sets": {c: [n for n in DOMAIN if labels[n] == c] for c in ("P",) + OPTIONS},
        "cell_checks": {"tables_verified": len(tables), "examples": demo},
    }


if __name__ == "__main__":
    print(json.dumps(main(), sort_keys=True, indent=2))
