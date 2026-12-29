"""Small adversarial examples for the lift arguments of Short-Bonds.tex.

This tests the graph accounting only. The graphs need not minimize energy.
All coordinates are axial integer coordinates in a triangular lattice.
Run with Python 3.10+ and the standard library.
"""
from collections import Counter
from itertools import product
from random import Random

FORWARD = ((1, 0), (0, 1), (-1, 1))
STEPS = FORWARD + tuple((-i, -j) for i, j in FORWARD)


def require(test, why):
    if not test:
        raise ArithmeticError(why)


def orbit(u, period):
    return u[0] % period, u[1]


def arcs(u, period, quotient, vacant):
    """Directed arcs with orbit names for their underlying undirected edges."""
    x, y = u
    for k, (dx, dy) in enumerate(STEPS):
        v = x+dx, y+dy
        if orbit(v, period) in vacant:
            continue
        # Always orient the edge along FORWARD, even across the seam.
        start = u if k < 3 else v
        i, j = orbit(start, period)
        eid = i, j, k % 3
        yield (orbit(v, period) if quotient else v), eid


def inspect(Y, p, quotient, vacant):
    inside, outside, contacts = Counter(), set(), 0
    degree = 0
    for u in Y:
        for v, eid in arcs(u, p, quotient, vacant):
            degree += 1
            if v in Y:
                inside[eid] += 1
            else:
                contacts += 1
                outside.add(v)
    require(all(c % 2 == 0 for c in inside.values()), "arc parity")
    edges = Counter({z: c//2 for z, c in inside.items()})
    if quotient:
        require(all(c == 1 for c in edges.values()), "quotient multiplicity")
    deficit = 3*len(Y)-edges.total()
    require(2*deficit == 6*len(Y)-degree+contacts, "degree identity")
    require(deficit >= int(bool(Y)), "nonempty deficit")
    return outside, edges, contacts, deficit


def test_set(Y, period, vacant=frozenset()):
    S, E, cut, d = inspect(Y, period, False, vacant)
    m = Counter(orbit(u, period) for u in Y)
    s = Counter(orbit(u, period) for u in S)
    layer_edges = Counter()
    ds = cs = ss = 0
    naive_fails = False
    for k in range(1, max((m+s).values(), default=0)+1):
        L = {o for o in m if m[o] >= k}
        B = {o for o in s if m[o] < k <= m[o]+s[o]}
        N, Ei, ci, di = inspect(L, period, True, vacant)
        require(N <= B, "boundary missing from assigned layer")
        naive_fails |= not N <= set(s)-set(m)
        layer_edges.update(Ei)
        ds += di
        cs += ci
        ss += len(B)
    require(ss == len(S), "conservation of exterior sites")
    require(E <= layer_edges, "all nonnegative weights controlled")
    require(d-ds == layer_edges.total()-E.total(), "internal edge discrepancy")
    require(2*(d-ds) == cut-cs, "exact cut discrepancy")
    require(d <= ds+3*len(S), "degree six bound")
    return int(d > ds), int(naive_fails), d-ds


def test_layers():
    nodes = list(product(range(-2, 2), range(3)))
    for p in (1, 2, 3, 4, 5):
        total = loss = fail = worst = 0
        for mask in range(1, 2**len(nodes)):
            Y = {u for i, u in enumerate(nodes) if (mask >> i) & 1}
            positive, naive, gap = test_set(Y, p)
            total += 1
            loss += positive
            fail += naive
            worst = max(worst, gap)
        require((loss > 0) == (p <= 4), "unexpected cross-seam edges")
        require((fail > 0) == (p <= 3), "unexpected multiplicity effect")
        print("P", p, "sets", total, "need cut term", loss,
              "naive projection fails", fail, "max deficit difference", worst)
    rand = Random(291226)
    for _ in range(500):
        p = rand.randrange(1, 10)
        vacant = {v for v in product(range(p), range(-3, 5)) if rand.randrange(6) == 0}
        Y = {v for v in product(range(-17, 21), range(-2, 4))
             if orbit(v, p) not in vacant and rand.randrange(7) < 2}
        test_set(Y, p, vacant)
    print("500 additional lifts with periodic vacancies passed.")


def winding_orbits(Y, p):
    """Detect nonzero period shifts around cycles, retaining loops."""
    level = {}
    for root in Y:
        if root in level:
            continue
        todo = [root]
        level[root] = 0
        while todo:
            x, y = u = todo.pop()
            for dx, dy in STEPS:
                v = orbit((x+dx, y+dy), p)
                if v not in Y:
                    continue
                new = level[u]+(x+dx)//p
                if v in level:
                    if level[v] != new:
                        return True
                else:
                    todo.append(v)
                    level[v] = new
    return False


def test_winding():
    for p in range(1, 7):
        sites = list(product(range(p), range(2)))
        count = 0
        least = None
        for mask in range(1, 2**len(sites)):
            Y = {u for j, u in enumerate(sites) if (mask >> j) & 1}
            if not winding_orbits(Y, p):
                continue
            d = inspect(Y, p, True, frozenset())[3]
            # Here every edge is exactly one unit long.
            require(d >= 2*p, "winding deficit")
            least = d if least is None else min(least, d)
            count += 1
        require(least == 2*p, "straight strip equality case")
        print("P", p, "winding sets", count, "least deficit", least)


def test_sharpness():
    for m in range(1, 31):
        Y = set(product(range(m), repeat=2))
        S, _, _, d = inspect(Y, 1, False, frozenset())
        require(len(S) == 4*m+2 and d == 4*m-1, "triangular patch")
    print("Triangular patches m=1..30 have boundary 4m+2 and deficit 4m-1.")


if __name__ == "__main__":
    test_layers()
    test_winding()
    test_sharpness()
    print("PASS. Finite graph tests only.")
