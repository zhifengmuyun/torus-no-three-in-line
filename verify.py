"""Exact checks for rectangular toric caps. Run with Python 3.9 or newer."""
from itertools import combinations, product
from math import comb, gcd, lcm
import json
import random


def factor(n):
    factors = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            factors[p] = factors.get(p, 0) + 1
            n //= p
        p = 3 if p == 2 else p + 2
    if n > 1:
        factors[n] = 1
    return factors


def p_order(value, p, limit):
    if value == 0:
        return limit
    exponent = 0
    while exponent < limit and value % p == 0:
        value //= p
        exponent += 1
    return exponent


def compact(values, p, a, b):
    """Keep the a-digit windows at all first disagreements, without padding."""
    heights = [y % (p**b) for y in values]
    positions = set()
    for s, t in combinations(set(heights), 2):
        start = p_order(s - t, p, b)
        positions.update(range(start, min(start + a, b)))
    keep = sorted(positions)
    if len(keep) > a * max(0, len(set(heights)) - 1):
        raise AssertionError("digit bound")
    powers = [(p**old, p**new) for new, old in enumerate(keep)]
    return len(keep), [sum((y // old % p) * new for old, new in powers)
                       for y in heights]


def compress_board(points, width, height):
    """Compress each shared prime separately and assemble by CRT."""
    factors = factor(height)
    moduli = []
    columns = []
    for p, a in factor(width).items():
        b = factors.get(p, 0)
        used, digits = compact([y for _, y in points], p, a, b)
        if used:
            moduli.append(p**used)
            columns.append(digits)
    height_out = 1
    for modulus in moduli:
        height_out *= modulus
    result = [0] * len(points)
    for modulus, digits in zip(moduli, columns):
        rest = height_out // modulus
        coefficient = rest * pow(rest, -1, modulus)
        for i, value in enumerate(digits):
            result[i] += coefficient * value
    return height_out, [(x, y % height_out) for (x, _), y in zip(points, result)]


def collinear(points, m, n):
    """Independent oracle via subgroup order and exponent (lattice minors)."""
    (x, y), (s, t), (v, w) = points
    ux, uy, vx, vy = s - x, t - y, v - x, w - y
    index = gcd(m*n, m*uy, m*vy, n*ux, n*vx, ux*vy - vx*uy)
    order = m*n // index
    exponent = lcm(m // gcd(m, ux), n // gcd(n, uy),
                   m // gcd(m, vx), n // gcd(n, vy))
    return order == exponent


def check(condition, detail):
    if not condition:
        raise AssertionError(detail)


def two_per_column(width):
    length = (width - 1).bit_length()
    points = []
    for x in range(width):
        high = sum(((x >> j) & 1) * width**(j + 1) for j in range(length - 1))
        points.extend([(x, high), (x, high + 1)])
    return width**length, points


def direct_oracle_test():
    """List all direction orbits at the origin, including all nonprimitive ones."""
    cases = 0
    for m in range(2, 11):
        for n in range(1, 16):
            board = list(product(range(m), range(n)))
            covered = set()
            for dx, dy in board:
                order = lcm(m // gcd(m, dx), n // gcd(n, dy))
                line = sorted((i*dx % m, i*dy % n) for i in range(order))
                covered.update(combinations(line, 2))
            for u, v in combinations(board[1:], 2):
                triple = ((0, 0), u, v)
                check(collinear(triple, m, n) == ((u, v) in covered), (m, n, triple))
                cases += 1
    return cases


def exhaustive_local_test():
    """All distinct height triples and all horizontal differences; horizontal base zero."""
    cases = 0
    for p, a, b in [(2, 1, 4), (2, 2, 3), (3, 1, 3), (3, 2, 2), (5, 1, 2)]:
        for heights in combinations(range(p**b), 3):
            used, values = compact(heights, p, a, b)
            for x1, x2 in product(range(p**a), repeat=2):
                xs = [0, x1, x2]
                triple = list(zip(xs, heights))
                mapped = list(zip(xs, values))
                check(collinear(triple, p**a, p**b) == collinear(mapped, p**a, p**used),
                      (p, a, b, triple, mapped))
                cases += 1
    return cases


def stress_test(seed=190109012):
    """Mixed primes, long common prefixes, carry/borrow, and repeated coordinates."""
    rng = random.Random(seed)
    widths = (2, 4, 6, 9, 10, 12, 15, 18, 20, 30, 36)
    cases = reduced = collisions = 0
    for i in range(484):
        m = widths[i % len(widths)]
        n = 7**rng.randrange(3)
        for p, a in factor(m).items():
            n *= p**rng.choice([0, 1, a, a+1, 8, 16, 29])
        k = rng.randrange(3, 10)
        offset = rng.randrange(n)
        points = []
        for j in range(k):
            if j and j % 4 == 0:
                y = points[-1][1]
            else:
                step = m**rng.randrange(10)
                y = (offset + rng.choice([-1, 0, 1, m-1]) * step) % n
            points.append((rng.randrange(m), y))
        small, images = compress_board(points, m, n)
        check(gcd(n, m**(k-1)) % small == 0, (m, n, small))
        reduced += small < n
        collisions += len(set(images)) < len(set(points))
        for indices in combinations(range(k), 3):
            before = [points[t] for t in indices]
            after = [images[t] for t in indices]
            check(collinear(before, m, n) == collinear(after, m, small),
                  (m, n, small, before, after))
            cases += 1
    return {"seed": seed, "configurations": 484, "strict_height_reductions": reduced,
            "configurations_with_projection_collisions": collisions, "indexed_triples": cases}


def construction_test():
    cases = 0
    for m in range(2, 41):
        n, points = two_per_column(m)
        check(len(set(points)) == 2*m, m)
        for triple in combinations(points, 3):
            check(not collinear(triple, m, n), (m, n, triple))
        cases += comb(2*m, 3)
    return {"width_min": 2, "width_max": 40, "triples": cases}


if __name__ == "__main__":
    result = {
        "direct_direction_orbits": {"widths": [2, 10], "heights": [1, 15],
                                    "boards": 135, "origin_triples": direct_oracle_test()},
        "exhaustive_local_distinct_heights": exhaustive_local_test(),
        "whole_configuration_compression": stress_test(),
        "two_per_column_construction": construction_test(),
    }
    print(json.dumps(result, indent=2))
