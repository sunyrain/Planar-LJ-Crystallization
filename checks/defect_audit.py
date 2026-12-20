# SPDX-License-Identifier: CC-BY-4.0
"""Finite checks for Sections 4, 7, and 8 of the integrated draft.

The price comparisons, star transitions and deletion counts use exact arithmetic.
The geometric examples use floating point to test the rules on triangulations.
"""

import math
from collections import Counter
from fractions import Fraction as Q
from itertools import product

import numpy as np
from scipy.spatial import Delaunay, cKDTree

if not __debug__:
    raise SystemExit("Keep assertions enabled")


# Exact finite closure, any degree. States remember an active starting spoke.
# G=0 (good length), S=1 (other short), L=2 (long). Unit=gamma/2.
# A vertex with all long spokes is checked analytically via its angle sum.
def closure():
    g = 9 * Q(1, 50) ** 2 / Q(51, 50) ** 8
    assert 1 / g == Q(5085327174489, 15625000000) < 326
    assert Q(445, 1000) / 8 > g
    # The particle radius is an input from Corollary H.3.
    radius = Q("1.43435433")
    b_low = Q("0.86602540378")
    assert b_low**2 < Q(3, 4)
    margin = Q(9, 52) - radius / 12
    assert margin > Q(".05354739")
    assert Q(1, 6) - radius / 12 > Q(".04713713") > Q(13, 288)
    assert Q(9, 26) - radius * (1 - b_low) > Q(".15398680")
    assert Q(1, 3) - radius * (1 - b_low) > Q(".14116629")
    assert margin / (2 * radius) > Q(".0186")
    todo = [(j, j, False, 0) for j in (0, 1)]
    seen = set(todo)
    for first, i, bad, n in todo:
        for j, k in product(range(3), repeat=2):
            fail = bool(bad or i or j or k)
            if i == j == 2:
                credit = 0
            elif 2 in (i, j, k):
                credit = 2
            else:
                credit = i + j + 2 * k
            amount = min(2, n + credit)
            assert not (j == first and fail and amount < 2)
            z = first, j, fail, amount
            if z not in seen:
                seen.add(z)
                todo.append(z)
    print("finite closure, states and transitions", len(seen), 9 * len(seen))


C = Counter()
D = 0.445
gamma = 9 * 0.02**2 / 1.02**8


def audit(p):
    n = len(p)
    C["samples"] += 1
    assert cKDTree(p).query(p, k=2)[0][:, 1].min() >= 0.855 - 1e-10
    t = Delaunay(p)
    f = t.simplices
    C["faces"] += len(f)
    C["vertices"] += n
    v = p[f]
    edge = np.roll(v, -1, axis=1) - v
    r = np.linalg.norm(edge, axis=2)
    assert np.all(
        edge[:, :, 0] * np.roll(edge[:, :, 1], -1, axis=1)
        - edge[:, :, 1] * np.roll(edge[:, :, 0], -1, axis=1)
        > 0
    )
    w = np.where(r >= 1.31, D, np.where(r < 0.93, 32.0, 36.0) * (r - 1) ** 2 / r**8)
    g = ((r >= 0.98) & (r <= 1.02)).all(axis=1)
    count = np.bincount(f[g].ravel(), minlength=n)
    assert count.max() <= 6
    bad = count != 6
    hull = np.unique(t.convex_hull)
    assert bad[hull].all()
    s = r < 2.1
    c = s.sum(axis=1)
    C["pair faces"] += int((c == 1).sum())
    C["all isolated faces"] += int((c == 0).sum())
    a = -np.roll(edge, 1, axis=1)
    ang = (
        np.arctan2(
            abs(a[:, :, 0] * edge[:, :, 1] - a[:, :, 1] * edge[:, :, 0]),
            (a * edge).sum(axis=2),
        )
        / np.pi
    )
    b = (w + np.roll(w, 1, axis=1) + 2 * np.roll(w, -1, axis=1)) / 8
    share = np.where((c >= 2)[:, None], b, 1.5 * D * ang)
    for i, j in np.argwhere((c == 1)[:, None] & s):
        share[i, j] = share[i, (j + 1) % 3] = (
            D * (1 - 1.5 * ang[i, (j + 2) % 3]) + w[i, j] / 2
        ) / 2
    assert np.abs(share.sum(axis=1) - w.sum(axis=1) / 2).max() < 1e-9
    m = np.bincount(f.ravel(), share.ravel(), minlength=n)
    # H_x >= D. The minimal hull contribution suffices for the count test.
    m[hull] += D
    assert (m[bad] >= gamma - 2e-12).all()
    # Directed edges and the actual outward boundary of the union.
    tri = f[g]
    E = {
        (int(i), int(j)) for i, j in zip(tri.ravel(), np.roll(tri, -1, axis=1).ravel())
    }
    S = [(i, j) for i, j in E if (j, i) not in E]
    if not S:
        return
    i, j = np.array(S).T
    assert bad[i].all() and bad[j].all()
    out = np.bincount(i, minlength=n)
    assert np.array_equal(out, np.bincount(j, minlength=n))
    z = np.zeros_like(p)
    for x in (i, j):
        np.add.at(z, x, (p[j] - p[i]) / 2)
    assert np.linalg.norm(z, axis=1).max() <= 1.02 + 1e-11
    C["2 sectors"] += int((out == 2).sum())
    C["3 sectors"] += int((out == 3).sum())
    assert out.max() <= 3


def check_thinning():
    """Exact integer check of defect counts inside an otherwise full lattice."""
    steps = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]
    for k in (1, 2, 3, 4, 5, 8, 15, 16, 32, 64):
        tile = set(product(range(-k, k), repeat=2))
        gone = {(x, y) for x, y in tile if x % 2 or y % 2}
        retained = tile - gone
        new_bad = {(x + i, y + j) for x, y in gone for i, j in steps} - gone
        assert len(gone) == 3 * k * k and len(retained) == k * k
        assert retained <= new_bad and len(new_bad) == k * k + 8 * k
        print(
            "thinning k, new incomplete, ratio to k", k, len(new_bad), len(new_bad) / k
        )


if __name__ == "__main__":
    closure()
    rng = np.random.default_rng(670512)
    rt = math.sqrt(3) / 2
    grid = np.array([(i + j / 2, rt * j) for i in range(-6, 7) for j in range(-6, 7)])
    for k in range(450):
        p = grid[rng.random(len(grid)) < rng.uniform(0.35, 1)]
        p = p * rng.uniform(0.983, 1.025) + rng.uniform(-0.028, 0.028, p.shape)
        if k % 3 == 0:
            p[:, 0] += np.where(p[:, 0] > 0, 20, 0)
        audit(p)
    for k in range(30):
        # Three disjoint sectors, all radial edges strictly within the band.
        R = 1.019
        alpha = 2 * math.asin(0.999 / (2 * R))
        a = (
            np.array([i * 2 * math.pi / 3 + t for i in range(3) for t in (0, alpha)])
            + k * 0.1
        )
        audit(np.r_[[[0, 0]], R * np.stack([np.cos(a), np.sin(a)], axis=1)])
    for n in (4, 8, 16, 32):
        a = np.arange(n) * 2 * np.pi / n
        audit(np.stack([np.cos(a), np.sin(a)], axis=1) / (2 * np.sin(np.pi / n)))
    for d in (2.1, 4.2, 10, 1000, 100000):
        audit(np.array([[0.0, 0.0], [1.0, 0.0], [0.499, d]]))
        audit(np.array([[0.0, 0.0], [1.0, 0.0], [d, 0.0001]]))
    print(C)
    check_thinning()
