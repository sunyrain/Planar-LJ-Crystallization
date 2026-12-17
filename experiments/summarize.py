"""Same-size comparisons of relaxed local minima and two aligned split controls."""
import csv
import numpy as np
from clusters import HERE, STARTS, SIZES, order, potential


def main():
    with (HERE/"clusters.csv").open() as f:
        rows = list(csv.DictReader(f))
    with (HERE/"positions.csv").open() as f:
        xy = {}
        for p in csv.DictReader(f):
            key = (int(p["N"]), p["start"])
            xy.setdefault(key, []).append((float(p["x"]),float(p["y"])))
    assert len(rows) == len(xy) == len(STARTS)*len(SIZES)
    comparisons = []
    for n in SIZES:
        batch = {r["start"]:r for r in rows if int(r["N"]) == n}
        assert set(batch) == set(STARTS)
        for name, row in batch.items():
            p = np.array(xy[n, name])
            assert len(p) == n and int(row["success"]) and float(row["max_force"]) < 1.e-4
            e, grad = potential(p.ravel())
            assert abs(e-float(row["energy"])) < 1.e-8
            assert abs(order(p,1.2)[0]-float(row["global6"])) < 1.e-8
        best = min(batch.values(), key=lambda u:float(u["energy"]))
        tilt = batch["tilt_30"]
        aligned = min(float(batch[k]["energy"]) for k in ["aligned_0","aligned_30"])
        comparisons.append(dict(N=n, best_start=best["start"], best_energy=best["energy"],
                            best_excess=best["excess"], best_global=best["global6"], best_local=best["local6"],
                            best_min_global_across_cutoffs=min(float(best[k]) for k in
                                                              ["global6","global6_short","global6_long"]),
                            tilt_energy=tilt["energy"], tilt_global=tilt["global6"], tilt_local=tilt["local6"],
                            gap=tilt["gap"], gap_to_aligned=(float(tilt["energy"])-aligned)/np.sqrt(n),
                            centered_gap=batch["centered_30"]["gap"], max_force=max(float(r["max_force"]) for r in batch.values())))
    with (HERE/"summary.csv").open("w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=comparisons[0])
        w.writeheader()
        w.writerows(comparisons)
    print(comparisons[-1])
    print(min(r["best_min_global_across_cutoffs"] for r in comparisons))


if __name__ == "__main__":
    main()
