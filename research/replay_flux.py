"""Independent, standard-library replay of the alternative triangle budget.

Evaluate the Cartesian fifth powers and interpolate in the Bernstein basis.
No import of the monomial construction or of a symbolic algebra package.
The degree bounds and the geometric covering are justified in Flux-Budget.pdf.
"""
from fractions import Fraction as F
from itertools import product
from math import comb, lcm
from operator import mul
from pathlib import Path
import argparse
import json
from hashlib import sha256

A = F(1, 5)
NODES = tuple(F(i, 17) for i in range(18))
ROOTS = tuple(F(i, 4) for i in range(5))
KNOTS = tuple(map(F, ("1.095", "1.31", "1.84", "1.96", "2")))


def require(condition, msg):
    if not condition:
        raise ValueError(msg)


def transform(nodes):
    """Invert the evaluation matrix over Q, including both endpoints."""
    n = len(nodes) - 1
    rows = [[comb(n, j) * x**j * (1-x)**(n-j) for j in range(n+1)] +
            [int(i == j) for j in range(n+1)] for i, x in enumerate(nodes)]
    for i in range(n+1):
        pivot = rows[i][i]
        require(pivot, "Degenerate interpolation grid")
        rows[i] = [q/pivot for q in rows[i]]
        for k in range(n+1):
            if i != k:
                t = rows[k][i]
                rows[k] = [v - t*w for v, w in zip(rows[k], rows[i])]
    inv = [row[n+1:] for row in rows]
    scale = lcm(*(v.denominator for row in inv for v in row))
    return scale, [[int(v*scale) for v in row] for row in inv]


def reconstruct(samples, operators):
    shape = tuple(len(matrix) for _, matrix in operators)
    scale = lcm(*(v.denominator for v in samples.values()))
    data = {index: int(v*scale) for index, v in samples.items()}
    require(len(data) == len(list(product(*map(range, shape)))), "Incomplete sample grid")
    for axis, (factor, matrix) in enumerate(operators):
        scale *= factor
        new = {}
        for key in product(*(range(1 if i == axis else n) for i, n in enumerate(shape))):
            def at(j):
                return key[:axis] + (j,) + key[axis+1:]
            line = [data[at(j)] for j in range(shape[axis])]
            for i, row in enumerate(matrix):
                new[at(i)] = sum(map(mul, row, line))
        data = new
    arg = min(data, key=data.get)
    require(data[arg] > 0, f"Nonpositive coefficient at {arg}")
    stream = "".join(f"{F(data[i], scale)}\n" for i in sorted(data))
    return {"count": len(data), "minimum": str(F(data[arg], scale)), "index": list(arg),
            "sha256": sha256(stream.encode("ascii")).hexdigest()}


def fifth(x, square):
    """Real part and imaginary coefficient in (x+i h)^5, with square=h^2."""
    a, b = F(1), F(0)
    for _ in range(5):
        a, b = x*a - square*b, a + x*b
    return a, b


def sample(piece, sign, u, v, r):
    if piece == 4:
        t = A*u
        z = 2+t*v
    else:
        z = (1-v)*KNOTS[piece] + v*KNOTS[piece+1]
        t = (z-2)*u if sign == -1 and piece else sign*A*u
    d = (A-abs(t))*r
    X, Y = 1+t+d, 1+t-d
    x = (z*z+X-Y)/(2*z)
    square = X-x*x
    U, V = fifth(x, square)
    W, Z = fifth(z-x, square)
    # The long edge points left. The two short edges have opposite heights.
    P, Q = 6-5*X, 6-5*Y
    long_flux = (-F(31, 50)*(z*z-F(6, 5))/(F("1.31")**2-F(6, 5)),
                 -F(31, 50), F(31, 3)*(z-F("1.9")), F(31, 50), F(31, 50))[piece]
    real, imag = P*U+Q*W-long_flux, P*V-Q*Z
    budget = F("1.735") if piece else F(".61")+F("4.35")*(z-KNOTS[0])
    for a in (X-1, Y-1):
        budget += 34*a*a - 140*a**3 + 235*a**4
    return z**5 * (budget**2 - real**2 - square*imag**2)


def replay():
    out = {}
    grid = [F(i, 14) for i in range(15)]
    short = transform(grid)
    for left, right, k in ((".855", ".93", 32), (".93", "1.09545", 36)):
        samples = {}
        for i, q in enumerate(grid):
            x = F(left)*(1-q) + F(right)*q
            a = x*x-1
            samples[i,] = F(39, 10)*k - x**8*(1+x)**2*(34-140*a+235*a*a)
        out["short_"+str(k)] = reconstruct(samples, [short])
    uv = transform(NODES)
    w = transform([x*x for x in ROOTS])
    cases = list(product(range(4), (-1, 1))) + [(4, 1)]
    for piece, sign in cases:
        key = "piece_"+str(piece)+("_minus" if sign < 0 else "_plus")
        samples = {(i, j, k): sample(piece, sign, u, v, r)
                   for i, u in enumerate(NODES) for j, v in enumerate(NODES)
                   for k, r in enumerate(ROOTS)}
        out[key] = reconstruct(samples, [uv, uv, w])
        print(key, out[key]["count"], "positive, argmin", out[key]["index"], flush=True)
    require(sum(row["count"] for row in out.values()) == 14610, "Incorrect coefficient count")
    return out


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--report", type=Path, help="write exact minima to a new JSON file")
    args = cli.parse_args()
    result = replay()
    if args.report:
        with args.report.open("x", encoding="utf-8", newline="\n") as file:
            json.dump(result, file, indent=2)
            file.write("\n")
    else:
        ref = Path(__file__).with_name("flux_minima.json")
        require(result == json.loads(ref.read_text(encoding="utf-8")), "Different Bernstein minima")
    print("PASS  14610 coefficients reconstructed by Cartesian evaluation and rational interpolation")
