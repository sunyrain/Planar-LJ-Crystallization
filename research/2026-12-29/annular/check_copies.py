"""Rational checks of the correction (5) and first-order cancellations.
This is a finite accounting test with asymmetric site and vacancy patterns.
It does not compute a ground state or verify analytic inequalities.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product


def require(test, name):
    if not test:
        raise ArithmeticError(name)


@lru_cache(maxsize=None)
def potential(distance):
    # Test at a rational parameter. Counting identities are kernel independent.
    q = Q(1060911, 1000000*distance**6)
    return q*q-2*q


def pair(U, W, shift):
    return sum((potential(abs(x-y-shift)) for x in U for y in W), Q(0))


def energy(U):
    return sum((potential(abs(x-y)) for x, y in combinations(U, 2)), Q(0))


def test_copies():
    offsets = (-3, -2, -1, 1, 2, 3)
    patterns = [tuple(k-2 for k in range(5) if (m >> k) & 1) for m in range(32)]
    external = (-9, -5, 6, 7, 10)
    period = 24
    bulk = Q("-3.3825")
    count = population = corrected = sign_pos = sign_neg = 0
    # Direct half-row energies for the full repeated configurations.
    periodic = {}
    for u in patterns:
        row = u+external
        periodic[u] = (energy(row)-bulk*len(row)
                       + sum(pair(row, row, j*period) for j in offsets)/2)
    for old, new in product(patterns, repeat=2):
        # Keep all neighbour cells frozen at the old configuration.
        frozen = external + tuple(y+j*period for j in offsets for y in old+external)
        single = (energy(old)-energy(new)-bulk*(len(old)-len(new))
                  + pair(old, frozen, 0)-pair(new, frozen, 0))
        repeated = periodic[old]-periodic[new]
        sigma = sum(pair(old, old, j*period)+pair(new, new, j*period)
                    - pair(old, new, j*period)-pair(new, old, j*period)
                    for j in offsets)
        require(2*(repeated-single) == -sigma, "signed image correction")
        count += 1
        population += len(old) != len(new)
        corrected += repeated != single
        sign_pos += repeated > single
        sign_neg += repeated < single
    require(sign_pos and sign_neg, "both signs should occur")
    print("Image comparisons", count, "with population change", population)
    print("Nonzero corrections", corrected, "positive", sign_pos, "negative", sign_neg)


def test_collar():
    # Discrete interpolation with independent cutoff values at both endpoints.
    def factor(i):
        return min(Q(1), max(Q(0), Q(i-38, 4)))
    def displacement(i):
        return Q(2*i-5, 270), Q(3*i-110, 643)
    def actual(i, stage):
        p = (Q(i), Q(i*i % 7))
        w = (1, factor(i), 1-factor(i), 0)[stage]
        return tuple(x+w*d for x, d in zip(p, displacement(i)))
    n = 0
    for i, j in combinations(range(36, 45), 2):
        r0 = tuple(x-y for x, y in zip(actual(i, 3), actual(j, 3)))
        n2 = sum(x*x for x in r0)
        # Exact first derivative of the two-dimensional LJ interaction.
        alpha = Q("1.060912")
        slope = 12*alpha/n2**4-12*alpha**2/n2**7
        linear = []
        for k in range(4):
            inc = tuple(x-y-z for x, y, z in zip(actual(i, k), actual(j, k), r0))
            linear.append(slope*sum(x*y for x, y in zip(r0, inc)))
        require(linear[0]-linear[1]-linear[2]+linear[3] == 0, "Taylor terms")
        n += 1
    print("Pairwise linear cancellations", n)


if __name__ == "__main__":
    test_copies()
    test_collar()
    print("PASS. Finite accounting examples only.")
