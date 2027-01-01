"""Exact grid and junta thresholds for the finite examples in Few Values.

Python 3.10 or later, standard library only. No inputs and no file writes.
"""

from itertools import product
from math import comb


def grid_threshold(alphabet: tuple[int, ...], degree: int) -> tuple[int, tuple[int, ...]]:
    """Return W(A, degree) and a longest nonconstant word witnessing W - 1."""
    if degree < 1 or len(set(alphabet)) != len(alphabet) or len(alphabet) < 2:
        raise ValueError("A degree of at least one and distinct entries are required.")
    allowed = set(alphabet)
    width = degree + 1
    weights = tuple((-1) ** (degree - i) * comb(width, i) for i in range(width))
    best = ()
    for seed in product(alphabet, repeat=width):
        if len(set(seed)) == 1:
            continue
        word = list(seed)
        while True:
            if len(word) > len(alphabet) * degree:
                raise ArithmeticError("The root-count bound failed.")
            nxt = sum(c * value for c, value in zip(weights, word[-width:]))
            if nxt not in allowed:
                break
            word.append(nxt)
        if len(word) > len(best):
            best = tuple(word)

    # Check the extremal example using Lagrange interpolation on the seed.
    # For integer k >= width, the basis at i has absolute value
    # binom(k,i) * binom(k-i-1, degree-i).
    for k in range(width, len(best) + 1):
        value = sum(
            (-1) ** (degree - i) * comb(k, i) * comb(k - i - 1, degree - i) * best[i]
            for i in range(width)
        )
        if (k < len(best) and value != best[k]) or (k == len(best) and value in allowed):
            raise ArithmeticError("Interpolation and the recurrence disagree.")
    return len(best), best


def profiles(alphabet: tuple[int, ...], last: int) -> tuple[list[int], list[int]]:
    """Compute W and the slice threshold k via Filmus's formula."""
    grid = []
    junta = []
    for d in range(1, last + 1):
        grid.append(grid_threshold(alphabet, d)[0])
        junta.append(d + max((d // s) * (w - s) for s, w in enumerate(grid, 1)))
    return grid, junta


def main() -> None:
    examples = (
        ((0, 1, 2, 3), [4, 6, 7, 8, 9, 10, 10], [4, 8, 12, 16, 20, 24, 28]),
        ((0, 1, 3, 6), [3, 8, 8, 8, 9, 10, 10], [3, 8, 9, 16, 17, 24, 25]),
        ((0, 1, 4, 5), [2, 5, 6, 8, 8, 10, 10], [2, 5, 6, 10, 11, 15, 16]),
        ((0, 1, 257, 257**2), [2, 4, 4, 6, 6, 8, 9], [2, 4, 6, 8, 10, 12, 14]),
    )
    print("A | W(A,d), d = 1,...,7 | k(A,d), d = 1,...,7")
    for alphabet, expected_grid, expected_junta in examples:
        grid, junta = profiles(alphabet, 7)
        if grid != expected_grid or junta != expected_junta:
            raise ArithmeticError(f"Example mismatch for {alphabet}")
        print(f"{alphabet} | {grid} | {junta}")


if __name__ == "__main__":
    main()
