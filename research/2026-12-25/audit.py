"""Additional exact tests for Triangular-Grids. Run with python -B audit.py.

These are finite consistency tests. The covering and asymptotic arguments are
in the note. Nothing here is needed as an input to verify.py.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import isqrt

import verify as proof


UNITS = ((1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1))
ZERO = (0, 0)


def norm(p):
    i, j = p
    return i*i+i*j+j*j


def plus(x, y):
    return x[0]+y[0], x[1]+y[1]


def minus(x, y):
    return x[0]-y[0], x[1]-y[1]


def even(p):
    return p[0] % 2 == p[1] % 2 == 0


def coarse(p):
    return (p[0]-p[1]) % 3 == 0


def base(p):
    representatives = (ZERO, (1, 0), (0, 1))
    (r,) = [r for r in representatives if coarse(minus(p, r))]
    return minus(p, r)


def weight(p):
    u = F(31, norm(p)**3)
    return u*(2-u)


def allocate(p):
    near = [minus(p, e) for e in UNITS if coarse(minus(p, e))]
    assert len(near) == 3
    if norm(p) <= 7:
        eligible = [q for q in near if norm(q) == 3]
        assert len(eligible) == (2 if norm(p) == 4 else 1)
        return [(q, 1, weight(p)/len(eligible)) for q in eligible]
    if even(p):
        assert norm(p) >= 16
        denominator = sum(weight(q) for q in near)
        return [(q, 1, weight(p)*weight(q)/denominator) for q in near]
    (u,) = [q for q in near if even(q)]
    return [((u[0]//2, u[1]//2), 2, weight(p))]


def match(sites, x, y, q, k):
    z, t = x, y
    if k == 2:
        if plus(x, q) in sites:
            z = plus(x, q)
        elif minus(y, q) in sites:
            t = minus(y, q)
    assert z in sites and t in sites
    assert plus(z, q) not in sites and minus(t, q) not in sites
    assert norm(minus(t, plus(z, q))) <= 4*norm(q)
    return z, t


def local_patterns():
    # Test the three assignment rules and all possible local intermediate
    # states in a larger box, independent of the bounded sample enumeration.
    counts = Counter()
    for i in range(-34, 35):
        for j in range(-34, 35):
            p = i, j
            if coarse(p) or norm(p) <= 1:
                continue
            rows = allocate(p)
            assert sum(w for _, _, w in rows) == weight(p)
            for q, k, _ in rows:
                assert q != ZERO and coarse(q) and base(plus(p, q)) == plus(base(p), q)
                e = minus(p, q if k == 1 else plus(q, q))
                assert norm(e) == 1
                options = [set()] if k == 1 else [set(), {q}, {minus(p, q)}]
                for extra in options:
                    points = {ZERO, p} | extra
                    if any(norm(minus(u, v)) == 1 for u, v in combinations(points, 2)):
                        continue
                    match(points, ZERO, p, q, k)
                    counts[k] += 1
    print("Local assignments checked (one step, two steps)", counts[1], counts[2])


def independent_sets(points, chosen=frozenset()):
    if not points:
        yield chosen
        return
    x = points[0]
    yield from independent_sets(points[1:], chosen)
    remainder = [y for y in points[1:] if norm(minus(x, y)) != 1]
    yield from independent_sets(remainder, chosen | {x})


def sample_matchings():
    # All independent subsets of a 4 by 4 lattice rhombus. Costs use a=31.
    points = [(i, j) for i in range(4) for j in range(4)]
    displacements = {minus(x, y) for x in points for y in points}
    rows = {p: allocate(p) for p in displacements if not coarse(p) and norm(p) > 1}
    cases = total = 0
    for sites in independent_sets(points):
        cases += 1
        assert len({base(x) for x in sites}) == len(sites)
        left, right = Counter(), Counter()
        directions = set()
        for x in sites:
            for y in sites:
                p = minus(y, x)
                if coarse(p):
                    continue
                total += 1
                for q, k, amount in rows[p]:
                    z, t = match(sites, x, y, q, k)
                    left[q, z] += amount
                    right[q, t] += amount
                    directions.add(q)
        for loads in (left, right):
            for (q, _), amount in loads.items():
                assert 20*amount <= 19*weight(q)
        for q in directions:
            incoming = [y for y in sites if minus(y, q) not in sites]
            outgoing = [x for x in sites if plus(x, q) not in sites]
            assert len(incoming) == len(outgoing)
            full = Counter(base(x) for x in sites)
            full.subtract(plus(base(x), q) for x in sites)
            lists = Counter(base(y) for y in incoming)
            lists.subtract(base(plus(x, q)) for x in outgoing)
            assert +full == +lists and -full == -lists
            assert sum(left[q, x] for x in outgoing) == sum(right[q, y] for y in incoming)
    print("Independent subsets checked", cases, "ordered cross-class pairs", total)


def width_test():
    # Build all depth intervals directly from sorted events. Use integer
    # numerators for the physical sorting so no breakpoint is perturbed.
    pieces = checked = 0
    for _, a, j in proof.vectors(proof.RT):
        for lo, hi, sign, active in proof.segments(a, j):
            pieces += 1
            for u in (lo, (lo+hi)/2, hi):
                checked += 1
                m, d = u.numerator, u.denominator
                levels = (d-m, d+m, 2*d, 4*d)
                projection = abs(a*d+j*m)
                assert sign*(a*d+j*m) == projection
                cuts = sorted({0, *levels, *(max(0, v-projection) for v in levels)})
                measured = Counter()
                for start, end in zip(cuts, cuts[1:]):
                    # Take the right endpoint of every half-open interval.
                    ids = [k for k, z in enumerate(levels, 1) if end <= z < end+projection]
                    if ids:
                        measured[ids[0], ids[-1]] += end-start
                    # Reversed convention at the left endpoint.
                    closed = [k for k, z in enumerate(levels, 1)
                              if start < z <= start+projection]
                    assert ids == closed
                predicted = Counter({r: c*d+s*m for r, (c, s) in active.items()})
                assert all(v >= 0 for v in predicted.values())
                assert +predicted == measured
    print("Local affine width pieces", pieces, "endpoint and midpoint tests", checked)


def direct_sample():
    # Use integer Cartesian coordinates with vertical scale 1/sqrt(3),
    # and the midpoint alpha. Reconstruct all moved squared distances
    # from endpoint coordinates rather than the expanded polynomial.
    lo, hi, _, _ = proof.parameters()
    s, t = proof.S, proof.T
    b_lo = isqrt(3*s*s)//2
    _, _, frozen, _, cache = proof.frozen(lo, hi, b_lo)
    changes = proof.trial(lo, hi, b_lo, cache)[0]
    alpha = F(lo+hi, 2*s)
    radius_bin = max(range(proof.N), key=lambda k: changes[k]+frozen[k])
    slopes = (F(0), F(radius_bin, proof.N), F(1, 3), F(1, 2), F(1))
    for u in slopes:
        k = min(proof.N-1, u.numerator*proof.N//u.denominator)
        m, d = u.numerator, u.denominator
        frozen_sum = sum(cache[n][1]*abs(a*d+j*m) for n, a, j in proof.vectors(proof.R))
        assert frozen_sum**2 <= 4*(3*d*d+m*m)*frozen[k]**2
        changes_by_law = [0, 0, 0]
        depths = (d-m, d+m, 2*d, 4*d)
        for n, a, j in proof.vectors(proof.RT):
            proj = a*d+j*m
            if not proj:
                continue
            if proj < 0:
                a, j, proj = -a, -j, -proj
            levels = sorted({0, *depths, *(max(0, z-proj) for z in depths)})
            old = (alpha/n**3-1)**2
            for start, end in zip(levels, levels[1:]):
                ids = [r for r, z in enumerate(depths) if end <= z < end+proj]
                if not ids:
                    continue
                for law, row in enumerate(proof.LAWS):
                    x = a*(t//2)+sum(row[r][0] for r in ids)
                    y = 3*j*(t//2)+sum(row[r][1] for r in ids)
                    new_n = F(3*x*x+y*y, 3*t*t)
                    delta = (alpha/new_n**3-1)**2-old
                    changes_by_law[law] += proof.fixed_up(delta)*(end-start)
        best = min(changes_by_law)
        assert best < 0 and best*best >= (3*d*d+m*m)*changes[k]**2
    print("Direct finite support and Cartesian trial tests at", *(str(u) for u in slopes))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    local_patterns()
    sample_matchings()
    width_test()
    direct_sample()
    print("PASS. These checks supplement the analytic proof.")
