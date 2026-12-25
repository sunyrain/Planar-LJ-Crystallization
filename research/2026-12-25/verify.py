"""Rebuild the vector relaxation certificate. Python 3.9+, standard library only.

All decision arithmetic is integral or rational. Run without -O. No generated
files are read in forming the bounds. See the companion note for the proofs.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path

S = 10**24
R = 256
RT = 32
N = 32768
T = 10000
# Cartesian increments (a, b/sqrt(3)) / T at the four depths.
LAWS = (
    ((22, -54), (33, 46), (20, -2), (4, 0)),
    ((23, -82), (39, 39), (11, -5), (5, 2)),
    ((30, -79), (31, 39), (10, 0), (5, 5)),
)
# Depths in units of cos(theta)/2 as affine functions of u.
DEPTHS = ((0, 0), (1, -1), (1, 1), (2, 0), (4, 0))


def ceildiv(a, b):
    return -((-a) // b)


def sqrt_up(a, b):
    assert a >= 0 and b > 0
    return 0 if not a else 1 + isqrt((a - 1) // b)


def fixed_up(x):
    return ceildiv(S*x.numerator, x.denominator)


def decimal(a):
    return f"{a//S}.{a%S:024d}"


def vectors(radius):
    """One representative from each pair +/-p with 0 < |p| < radius."""
    bound = isqrt(4*radius**2//3) + 1
    assert 3*bound**2 > 4*radius**2
    for j in range(bound+1):
        for i in range(1 if not j else -bound, bound+1):
            n = i*i + i*j + j*j
            if n < radius**2:
                yield n, 2*i+j, j


def tail(k, radius):
    return F(8, k-2)*F(2, 2*radius-1)**(k-2)


def parameters():
    shells = Counter(n for n, _, _ in vectors(R))

    def z(k):
        lo = sum(2*m*(S//(n**(k//2))) for n, m in shells.items())
        hi = lo + 2*sum(shells.values()) + fixed_up(tail(k, R))
        return lo, hi

    a, b = z(6)
    c, d = z(12)
    assert b*100 < 638*S
    return S*a//d, ceildiv(S*b, c), len(shells), sum(shells.values())


def weights(n, lo, hi):
    c = n**3
    a, b = (hi, lo) if n == 1 else (lo, hi)
    low, high = a*(2*S*c-a)//(S*c*c), ceildiv(b*(2*S*c-b), S*c*c)
    assert 0 < low <= high
    return low, high


def frozen(lo, hi, b_lo):
    """Upper bounds for all bins, including all polar sign changes."""
    cache = {}
    intercept, slope = [0, 0], [0, 0]
    flips = [dict() for _ in range(N)]
    for n, a, j in vectors(R):
        if n not in cache:
            cache[n] = weights(n, lo, hi)
        sign = -1 if a < 0 else 1
        for k, w in enumerate(cache[n]):
            intercept[k] += w*sign*a
            slope[k] += w*sign*j
        if a < 0 and -a < j:
            point = F(-a, j)
            row = flips[(-a*N)//j].setdefault(point, [0, 0, 0, 0])
            for k, w in enumerate(cache[n]):
                row[2*k] += 2*w*a
                row[2*k+1] += 2*w*j
    radii = [0, 0]
    values = []
    for i in range(N+1):
        values.append(N*intercept[1]+i*slope[1])
        if i == N:
            break
        for k in range(2):
            radii[k] = max(radii[k], intercept[k]**2+3*slope[k]**2)
        for point in sorted(flips[i]):
            assert F(i, N) <= point < F(i+1, N)
            change = flips[i][point]
            for k in range(2):
                intercept[k] += change[2*k]
                slope[k] += change[2*k+1]
                radii[k] = max(radii[k], intercept[k]**2+3*slope[k]**2)
    # The lower sign vectors lie in the truncated frozen zonotope.
    # The upper norms cover the whole sector. Add the missing tail.
    lower = isqrt(radii[0]//12)
    rem = fixed_up(F(hi, 2*b_lo)*tail(5, R))
    upper = sqrt_up(radii[1], 12) + rem
    bounds = []
    for i, (y, z) in enumerate(zip(values, values[1:])):
        # Before dividing by 2*sqrt(3+u^2), convexity gives a/N + d*u.
        d = z-y
        a = y-i*d
        assert a > 0
        if 3*N*N*d < a*i:
            q = sqrt_up(y*y, 4*(3*N*N+i*i))
        elif 3*N*N*d > a*(i+1):
            q = sqrt_up(z*z, 4*(3*N*N+(i+1)**2))
        else:
            q = sqrt_up(a*a+3*(N*d)**2, 12*N*N)
        bounds.append(min(upper, q+rem))
    assert lower <= max(bounds) <= upper
    return lower, upper, bounds, rem, cache


def shift_table(law):
    shifts = {}
    for k in range(1, 5):
        a = d = 0
        for l in range(k, 5):
            a += law[l-1][0]
            d += law[l-1][1]
            assert 3*a*a+d*d <= 3*(T//100)**2
            shifts[k, l] = (a, d)
    return shifts


def energy_upper(n, a, j, sign, shift, lo, hi, w_high):
    """Upper bound in units 1/S for V(moved)-V(original)."""
    x, y = shift
    den = 3*T*T
    z = n*den + sign*(a*x+j*y)*3*T + 3*x*x+y*y
    assert z > 0
    # V+1 = (alpha * den^3 / z^3 - 1)^2.
    v = z**3
    error = max(abs(alpha*den**3-S*v) for alpha in (lo, hi))
    return ceildiv(error*error, S*v*v) - S + w_high


def difference(p, q):
    return p[0]-q[0], p[1]-q[1]


def segments(a, j):
    """Affine strip widths on the full closed interval, with shared endpoints."""
    points = {F(0), F(1)}
    for d in DEPTHS:
        for e in DEPTHS:
            x, y = difference(d, e)
            if j != y:
                z = F(x-a, j-y)
                if 0 < z < 1:
                    points.add(z)
    points = sorted(points)
    for left, right in zip(points, points[1:]):
        mid = (left+right)/2
        h, k = mid.numerator, mid.denominator

        def value(line):
            return k*line[0]+h*line[1]

        assert a*k+j*h != 0
        sign = 1 if a*k+j*h > 0 else -1
        x = (sign*a, sign*j)
        shifted = [difference(d, x) for d in DEPTHS]
        active = {}
        for r in range(1, 5):
            for s in range(r, 5):
                start = max(DEPTHS[r-1], shifted[s], key=value)
                end = DEPTHS[r] if s == 4 else min(DEPTHS[r], shifted[s+1], key=value)
                length = difference(end, start)
                if value(length) > 0:
                    active[r, s] = length
        assert sum(value(w) for w in active.values()) <= 4*k
        yield left, right, sign, active


def negative_endpoint(a, d, point):
    """Ceil of (a+d*u)/sqrt(3+u*u) for a nonpositive numerator."""
    p, q = point.numerator, point.denominator
    v = a*q+d*p
    assert v <= 0
    return -isqrt(v*v//(3*q*q+p*p))


def trial(lo, hi, b_lo, cache):
    events = defaultdict(lambda: [[0, 0] for _ in LAWS])
    shifts = [shift_table(law) for law in LAWS]
    count = 0
    for n, a, j in vectors(RT):
        count += 1
        w_high = cache[n][1]
        costs = {}
        for left, right, sign, active in segments(a, j):
            for k, table in enumerate(shifts):
                constant = linear = 0
                for key, (x, y) in active.items():
                    index = k, sign, key
                    if index not in costs:
                        costs[index] = energy_upper(
                            n, a, j, sign, table[key], lo, hi, w_high)
                    constant += x*costs[index]
                    linear += y*costs[index]
                events[left][k][0] += constant
                events[left][k][1] += linear
                events[right][k][0] -= constant
                events[right][k][1] -= linear
    # Each interval is cut at ALL width breakpoints and dyadic boundaries.
    knots = sorted(set(events) | {F(k, N) for k in range(N+1)})
    sums = [[0, 0] for _ in LAWS]
    eta = F(1, 100)
    rem = fixed_up(12*F(hi, b_lo)*eta*(1-eta/RT)**(-7)*tail(7, RT))
    results = [None]*N
    winners = Counter()
    pieces = len(events)-1
    for left, right in zip(knots, knots[1:]):
        h = left.numerator*N//left.denominator
        assert F(h, N) <= left < right <= F(h+1, N)
        candidates = []
        for k, line in enumerate(sums):
            if left in events:
                line[0] += events[left][k][0]
                line[1] += events[left][k][1]
            a, d = line
            # We need only one successful law per subinterval.
            if any(a*z.denominator+d*z.numerator >= 0 for z in (left, right)):
                continue
            v = max(negative_endpoint(a, d, left), negative_endpoint(a, d, right))
            candidates.append((v+rem, k))
        assert candidates
        bound, k = min(candidates)
        winners[k] += 1
        assert bound < 0
        results[h] = bound if results[h] is None else max(results[h], bound)
    for line, close in zip(sums, events[F(1)]):
        assert line[0]+close[0] == line[1]+close[1] == 0
    assert all(v is not None and v < 0 for v in results)
    return results, count, rem, pieces, len(knots)-1, [winners[k] for k in range(len(LAWS))]


def normal_bin(a, j):
    """Fold the normal of +/-p into 0 <= u <= 1, then take its bin."""
    for _ in range(3):
        if abs(a) <= abs(j):
            return min(N-1, N*abs(a)//abs(j))
        # Rotate the displacement by pi/3 in the (a,j) coordinates.
        assert (a+j) % 2 == 0
        a, j = (a-3*j)//2, (a+j)//2
    raise AssertionError("no representative in the sector")


def weighted_gap(hi, cache, table, changes, frozen_upper):
    # b*area(W_fr) = sum w_p |p| phi(nu_p) over opposite pairs.
    # The saving sum is bounded below by its finite positive part.
    gain = area = 0
    for n, a, j in vectors(R):
        h = normal_bin(a, j)
        w_lo, w_hi = cache[n]
        radius_lo = isqrt(n*S*S)
        gain -= w_lo*radius_lo*changes[h]
        area += w_hi*(radius_lo+1)*table[h]
    gain_lo = gain//(S*S)
    rem = fixed_up(F(frozen_upper*hi, S*S)*tail(5, R))
    area_hi = ceildiv(area, S*S)+rem
    gap = isqrt(4*gain_lo**2*S//area_hi)
    sigma_upper = sqrt_up(4*area_hi*S, 1)-gap
    return gain_lo, area_hi, gap, sigma_upper


def capacity_checks():
    """Rational checks for the spacing theorem, independent of trial laws."""
    assert F("1.06")/F(".71")**6 > 8
    assert F("1.061")/F(".57")**6 < 31
    assert F("1.061")*F(".38")/F(".71")**6 < F("3.15") < 3*F("1.06")
    assert 8 - 2 > 2*F(".38")

    def weight(n):
        u = F(31, n**3)
        return u*(2-u)

    assert 2*weight(7) < weight(4)
    first = (weight(4)+4*weight(13)+4*weight(19))/weight(3)
    assert first < F(".91")
    c = 1-F(31, 2*9**3)
    one_step = 2*F(65, 64)**2/(3*c)
    t = F(1, 6)
    two_step = 2*((1-t)**(-6)+(1+t)**(-6)+2*(1-t+t*t)**(-3)
                  + 2*(1+t+t*t)**(-3))/(64*c)
    assert one_step < F(".703") and two_step < F(".246")
    assert one_step+two_step < F(19, 20)
    return [decimal(fixed_up(z)) for z in (first, one_step, two_step)]


def compute():
    if not __debug__:
        raise RuntimeError("Run Python with assertions enabled.")
    lo, hi, shells, pairs = parameters()
    b_lo = isqrt(3*S*S)//2
    b_hi = b_lo+1
    assert 4*b_lo*b_lo < 3*S*S < 4*b_hi*b_hi
    assert 1060911640*S < lo*10**9 < hi*10**9 < 1060911641*S
    lower, upper, table, tail_fr, cache = frozen(lo, hi, b_lo)
    changes, count, tail_trial, pieces, intervals, winners = trial(lo, hi, b_lo, cache)
    gain, area, gap, sigma = weighted_gap(hi, cache, table, changes, upper)
    combined = [a+d for a, d in zip(table, changes)]
    radius = max(combined)
    saving = -max(changes)
    margin = 9*S//52-ceildiv(radius, 12)
    cost = 9*S//26-ceildiv(radius*(S-b_lo), S)
    digest = sha256()
    for k, (a, d) in enumerate(zip(table, changes)):
        digest.update(f"{k},{a},{d}\n".encode("ascii"))
    assert lower*10**8 > 143565422*S and upper*10**8 < 143565433*S
    assert F("1.06091164033180") < F(lo, S) < F(hi, S) < F("1.06091164040991")
    assert F(tail_trial, S) < F("0.000000007601")
    assert F(saving, S) > F("0.0013251171")
    assert F(radius, S) < F("1.433804333")
    assert F(upper-saving, S) < F("1.43433")
    assert F(gain, S) > F("0.0053119305")
    assert F(area, S) < F("4.964842169")
    assert F(gap, S) > F("0.0047679276") and F(sigma, S) < F("4.45162")
    assert margin*10**7 > 535932*S and cost*10**7 > 1540604*S
    summary = {
        "capacity_upper_first_single_double": capacity_checks(),
        "scale": S, "frozen_radius_cutoff": R, "trial_radius_cutoff": RT,
        "frozen_shells": shells, "frozen_pairs": pairs, "trial_pairs": count,
        "bins": N, "affine_intervals": pieces, "refined_intervals": intervals,
        "law_counts": winners,
        "alpha_lower": decimal(lo), "alpha_upper": decimal(hi),
        "frozen_radius_lower": decimal(lower), "frozen_radius_upper": decimal(upper),
        "frozen_tail_upper": decimal(tail_fr), "trial_tail_upper": decimal(tail_trial),
        "uniform_saving_lower": decimal(saving), "saving_bin": changes.index(-saving),
        "uncorrelated_radius_upper": decimal(upper-saving),
        "relaxed_radius_upper": decimal(radius), "radius_bin": combined.index(radius),
        "weighted_saving_lower": decimal(gain), "b_frozen_area_upper": decimal(area),
        "coefficient_gap_lower": decimal(gap), "relaxed_coefficient_upper": decimal(sigma),
        "linear_margin_lower": decimal(margin), "maximum_angle_cost_lower": decimal(cost),
        "bins_sha256": digest.hexdigest()
    }
    return summary


if __name__ == "__main__":
    result = compute()
    print(json.dumps(result, indent=2))
    reference = json.loads(Path(__file__).with_name("certificate.json").read_text("ascii"))
    if result != reference:
        raise AssertionError("computed values differ from certificate.json")
    print("PASS. Every field agrees with certificate.json.")
