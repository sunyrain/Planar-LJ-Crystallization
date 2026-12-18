"""Rational checks for the section and cap formulas in Two-Orientations.tex.

A coordinate (x,y) means (x,sqrt(3)*y). Areas, vertical distances and
horizontal-chord costs are recorded in units of sqrt(3). The samples do not
verify the analytic fixed-area inequality or the passage to BV.
"""
from fractions import Fraction as Q


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def det(p, q):
    return p[0]*q[1] - p[1]*q[0]


def rotate(p, c, s):
    """c=cos(theta), s=sin(theta)/sqrt(3)."""
    x, y = p
    return c*x-3*s*y, s*x+c*y


def rotation(t):
    return (1-3*t*t)/(1+3*t*t), 2*t/(1+3*t*t)


def polygon(extra):
    vertices = []
    for p in [(Q(1), Q(0)), *extra]:
        require(p[0]**2+3*p[1]**2 <= 1, "unit orbit")
        for _ in range(6):
            vertices.append(p)
            p = rotate(p, Q(1, 2), Q(1, 2))
    def chain(points):
        out = []
        for p in points:
            while len(out) >= 2:
                a, b = out[-2:]
                if det(a, b) + det(b, p) + det(p, a) > 0:
                    break
                out.pop()
            out.append(p)
        return out[:-1]
    return chain(sorted(vertices)) + chain(sorted(vertices, reverse=True))


def edges(P):
    return zip(P, P[1:]+P[:1])


def area(P):
    return sum(det(p, q) for p, q in edges(P))/2


def cap(P, y):
    """Direct clipping. Return width, area and open arc cost."""
    arc = []
    for p, q in edges(P):
        if p[1] >= y:
            arc.append(p)
        if (p[1]-y)*(q[1]-y) < 0:
            x = p[0]+(q[0]-p[0])*(y-p[1])/(q[1]-p[1])
            arc.append((x, y))
    xs = [x for x, h in arc if h == y]
    width = max(xs)-min(xs)
    cost = sum(det(p, q) for p, q in edges(arc) if max(p[1], q[1]) > y)
    return width, area(arc), cost


def sections(P):
    # Integrate the piecewise-linear widths by trapezoids from the top.
    heights = sorted({Q(0), *(y for x, y in P if y >= 0)}, reverse=True)
    result = []
    C = Q(0)
    for h in heights:
        w, direct, _ = cap(P, h)
        if result:
            old, old_h, _ = result[-1]
            C += (w+old)*(old_h-h)/2
            require(w >= old, "ordered widths")
        require(C == direct, "area by integration")
        result.append((w, h, C))
    require(2*C == area(P), "central section")
    return result


def B(data, u):
    old, old_h, old_C = data[0]
    if u <= old:
        return old_h*u
    for w, h, C in data[1:]:
        if u <= w:
            y = old_h-(old_h-h)*(u-old)/(w-old)
            return old_C+(old+u)*(old_h-y)/2+u*y
        old, old_h, old_C = w, h, C
    return old_C


def test_cap(P, data, widths):
    A = area(P)
    top = data[0][1]
    count = 0
    for k in range(-8, 9):
        y = top*k/9
        u, C, cost = cap(P, y)
        require(cost == 2*C+y*u, "signed chord area")
        a, F = C/(u*u), cost/u
        require(F == a*u+(B(data, u) if y >= 0 else A-B(data, u))/u, "active cap")
        require(F*F >= 2*A*a, "central comparison")
        for w in widths:
            if 2*a*w*w <= A:
                require(a*w+B(data, w)/w <= F, "minor supremum")
            if y <= 0 and 2*a*w*w >= A:
                require(a*w+(A-B(data, w))/w >= F, "major infimum")
            count += 1
    return count



def separated_labels():
    """Check both quartic bounds at the five Bernstein indices per interval."""
    from math import comb

    def multiply(p, q):
        out = [Q(0)]*(len(p)+len(q)-1)
        for i, u in enumerate(p):
            for k, v in enumerate(q):
                out[i+k] += u*v
        return out

    d = [Q(1, 2), Q(-3, 8), Q(-1, 6)]
    for lo, hi, g, floors in [
            (Q(1, 24), Q(1, 5), [1, 0, Q(-5, 3)], [4832, 16733, 24894, 29315, 30451]),
            (Q(1, 5), Q(1, 2), [1, Q(-1, 2), Q(-1, 2)], [3964, 6372, 6344, 4179, 508])]:
        p = [Q(157, 300)**2*u-v for u, v in zip(multiply(g, g), multiply(d, d))]
        p[0] -= Q(91, 500)**2
        a = [sum(p[k]*comb(k, j)*lo**(k-j)*(hi-lo)**j for k in range(j, 5))
             for j in range(5)]
        b = [sum(a[j]*comb(i, j)/comb(4, j) for j in range(i+1)) for i in range(5)]
        require([int(10**6*v) for v in b] == floors and all(v > 0 for v in b),
                "fourth-degree sector bound")
        print(f"PASS  Bernstein lower bounds in millionths on [{lo},{hi}] = {floors}")


def layer_and_mixture():
    b, M = Q(866, 1000), Q(7179, 5000)
    require(b**2 < Q(3, 4) and b/3 > Q(2, 7), "curvature")
    require(Q(22, 7)/12 < Q(4, 15), "short arc")
    for s in (Q(12, 7), Q(5, 2)):
        require(1-Q(8, 15)/s > 7*s/24, "concave endpoint bound")
    require(Q(22, 7)/2-Q(5, 4) < Q(1, 3) and Q(22, 7)/48 < Q(1, 3),
            "long arc")
    require(2-Q(1, 9) > Q(4, 15)+12*(1-b), "saturation")
    require(Q(1, 6)-M/12 == Q(2821, 60000), "three-label margin")
    ratio = (Q(1, 3)-M*(1-b))/(2*M-M*(1-b))
    require(ratio == Q(1057021, 20094021) and ratio > Q(21, 400) > Q(5, 161),
            "mixture coefficient")
    print(f"PASS  three-label layer estimates and two-label mixture factor > {ratio}")


def main():
    shapes = [[], [(Q(4, 5), Q(1, 3))], [(Q(12, 13), Q(1, 5))],
              [(Q(4, 5), Q(1, 3)), (Q(19, 20), Q(1, 7))]]
    angles = [Q(-1, 13), Q(0), Q(3, 37), Q(11, 60)]
    turns = [Q(1, 1000), Q(1, 40), Q(1, 9), Q(2, 13)]
    widths = [Q(i, 16) for i in range(1, 35)]
    ncap = nsection = nsharp = 0
    for shape in shapes:
        for angle in angles:
            P = [rotate(p, *rotation(angle)) for p in polygon(shape)]
            data = sections(P)
            ncap += test_cap(P, data, widths)
            for turn in turns:
                c, s = rotation(turn)
                require(c*c+3*s*s == 1 and c*c >= Q(3, 4) and c > 0, "angle")
                D = (c-1+s)/2
                require(0 < D < (3*s-12*s**3)/6, "chord comparison")
                rotated = sections([rotate(p, c, s) for p in P])
                for w in widths:
                    require(abs(B(data, w)-B(rotated, w)) <= D*w, "fixed section")
                    nsection += 1
                if not shape and not angle:
                    require(rotated[0][1]-data[0][1] == D, "hexagon sharpness")
                    nsharp += 1
    require((ncap, nsection, nsharp) == (9248, 2176, 4), "case count")
    print(f"PASS  {ncap} signed cap samples and {nsection} rotated section comparisons")
    print(f"PASS  {nsharp} exact hexagon support equalities")
    separated_labels()
    layer_and_mixture()
    print("Finite checks only. See Two-Orientations.tex for the geometric argument.")


if __name__ == "__main__":
    main()
