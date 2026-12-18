"""Diagnose the official replay difference without changing its pass criterion.

Recompute energies, gradients and order directly from the archived coordinates
and the isolated rerun.  These consistency checks do not assess global minima.
"""
import csv
import math
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
ORIGINAL = HERE.parents[1] / "experiments"
LOCAL = HERE / "planar"
SPACING = 0.990193636299901


def load(root, name):
    with (root / (name + ".csv")).open(newline="") as f:
        return list(csv.DictReader(f))


def compare(left, right):
    return left == right or math.isclose(float(left), float(right), rel_tol=1e-9, abs_tol=1e-11)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def differences(name):
    a, b = (load(root, name) for root in (ORIGINAL, LOCAL))
    require(len(a) == len(b) and list(a[0]) == list(b[0]), name)
    print(name, len(a), "rows")
    for col in a[0]:
        if col in {"N", "start", "seed", "atom"}:
            require(all(x[col] == y[col] for x, y in zip(a, b)), col)
        elif col == "best_start":
            print("  changed start labels", [(x["N"], x[col], y[col]) for x, y in zip(a, b)
                                             if x[col] != y[col]])
        else:
            count = sum(not compare(x[col], y[col]) for x, y in zip(a, b))
            worst = max(abs(float(x[col])-float(y[col])) for x, y in zip(a, b))
            print(f"  {col:30} outside tolerance {count:5}  max abs diff {worst:.10g}")
    return a, b


def recompute(root, rows):
    positions = defaultdict(list)
    for p in load(root, "positions"):
        positions[int(p["N"]), p["start"]].append(complex(float(p["x"]), float(p["y"])))
    require(len(positions) == len(rows) == 210, "configuration count")
    errors = defaultdict(float)
    for r in rows:
        n = int(r["N"])
        key = (n, r["start"])
        z = positions[key]
        require(len(z) == n and r["success"] == "1", key)
        grad = [0j]*n
        psi = [0j]*n
        nb = [0]*n
        energies = []
        for i in range(n):
            for j in range(i):
                dz = z[i]-z[j]
                length = abs(dz)
                v = length**-6
                energies.append(v*v-2*v)
                g = 12*(v-v*v)/dz.conjugate()
                grad[i] += g
                grad[j] -= g
                if length < 1.2*SPACING:
                    value = (dz/length)**6
                    psi[i] += value
                    psi[j] += value
                    nb[i] += 1
                    nb[j] += 1
        psi = [v/max(k, 1) for v, k in zip(psi, nb)]
        force = max(max(abs(g.real), abs(g.imag)) for g in grad)
        require(force < 1e-4, ("force", key, force))
        for col, value in [("energy", math.fsum(energies)), ("max_force", force),
                           ("global6", abs(sum(psi))/n), ("local6", math.fsum(map(abs, psi))/n)]:
            errors[col] = max(errors[col], abs(value-float(r[col])))
    print(root.name, "maximum absolute discrepancies from its own positions", dict(errors))
    require(max(errors.values()) < 1e-8, ("internal consistency", errors))


if __name__ == "__main__":
    a, b = differences("clusters")
    differences("positions")
    sa, sb = differences("summary")
    for x, y in zip(a, b):
        if not compare(x["energy"], y["energy"]):
            print("different energy", x["N"], x["start"], x["energy"], y["energy"])
    for root, rows in ((ORIGINAL, a), (LOCAL, b)):
        recompute(root, rows)
        by_start = {(x["N"], x["start"]): float(x["energy"]) for x in rows}
        spread = max(abs(by_start[x["N"], x["best_start"]]-by_start[x["N"], y["best_start"]])
                     for x, y in zip(sa, sb))
        print(root.name, "max energy difference between the two winning labels", spread)
    print("Both coordinate tables are internally consistent. Strict cross-run replay differs.")
