"""Free planar 12-6 clusters. All pairs are included in every optimization."""
import csv
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import numpy as np
from numba import njit
from scipy.optimize import minimize
from scipy.spatial.distance import pdist
from threadpoolctl import threadpool_limits

HERE = Path(__file__).resolve().parent
SIZES = [19, 37, 50, 61, 75, 91, 110, 127, 150, 169, 217, 271, 331, 397]
STARTS = ["hex", "disk", "jitter_a", "jitter_b", "rough_a", "rough_b",
          "tilt_15", "tilt_25", "tilt_30", "offset_30", "random_a", "random_b",
          "aligned_0", "aligned_30", "centered_30"]


def bulk(m):
    i, j = np.ogrid[-m:m+1, -m:m+1]
    q = i*i + i*j + j*j
    inv = q[q > 0].astype(float)**-3
    z6, z12 = inv.sum(), (inv**2).sum()
    return (z12/z6)**(1/6), -z6*z6/(2*z12)


A, E0 = bulk(256)


@njit(nogil=True)
def potential(flat):
    xy = flat.reshape(-1, 2)
    g = np.zeros_like(xy)
    energy = 0.
    for i in range(len(xy)):
        for j in range(i):
            dx, dy = xy[i, 0]-xy[j, 0], xy[i, 1]-xy[j, 1]
            inv = 1./(dx*dx + dy*dy)
            z = inv**3
            energy += z*(z-2)
            c = 12*inv*z*(1-z)
            g[i, 0] += c*dx
            g[i, 1] += c*dy
            g[j, 0] -= c*dx
            g[j, 1] -= c*dy
    return energy, g.ravel()


def by_radius(p, n):
    r2 = np.round((p*p).sum(1), 9)
    return p[np.lexsort((np.arctan2(p[:, 1], p[:, 0]), r2))[:n]]


def initial(n, name, seed):
    rng = np.random.default_rng(seed)
    m = int(np.sqrt(n))+5
    u, v = np.mgrid[-m:m+1, -m:m+1].reshape(2, -1)
    p = np.c_[u + .5*v, np.sqrt(.75)*v]
    if name in ("hex", "jitter_a", "jitter_b"):
        r = np.maximum.reduce([abs(u), abs(v), abs(u+v)])
        xy = p[np.lexsort((np.arctan2(p[:, 1], p[:, 0]), (p*p).sum(1).round(8), r))[:n]]
        if name != "hex":
            xy += rng.uniform(-.105, .105, (n, 2))
    elif name.startswith(("tilt", "offset", "aligned", "centered")):
        def rotated(v):
            a = np.radians(v)
            return p @ np.array([[np.cos(a), np.sin(a)], [-np.sin(a), np.cos(a)]])
        angle = int(name.split("_")[-1])
        a1, a2 = 0, angle
        if name.startswith("aligned"):
            a1 = a2
        if name.startswith("centered"):
            a1, a2 = -angle/2, angle/2
        q = rotated(a1)
        left = q[q[:, 0] <= 1.e-9] - [.475, 0.]
        q = rotated(a2)
        right = q[q[:, 0] >= -1.e-9] + [.475, .5 if name == "offset_30" else 0.]
        xy = np.vstack([by_radius(left, n//2), by_radius(right, n-n//2)])
    elif name.startswith("random"):
        # Isotropic random packing with a minimum distance only at initialization.
        free = []
        for _ in range(100000):
            a, t = rng.uniform(0, 2*np.pi), rng.uniform()
            point = np.array([np.cos(a), np.sin(a)])*np.sqrt(t*n*.46)
            if not free or np.min(np.sum((np.asarray(free)-point)**2, axis=1)) > .72**2:
                free.append(point)
                if len(free) == n:
                    break
        assert len(free) == n
        xy = np.array(free)
    else:
        xy = by_radius(p, n)
        if name != "disk":
            xy += rng.uniform(-.245, .245, (n, 2))
    return A*(xy-xy.mean(0))


def order(xy, ratio):
    z = xy[:, 0] + 1j*xy[:, 1]
    dr = z[None, :]-z[:, None]
    good = (np.abs(dr) < A*ratio) & (np.abs(dr) > 0)
    psi = np.sum(good*np.exp(6j*np.angle(dr)), 1)/np.maximum(1, good.sum(1))
    return abs(psi.mean()), np.abs(psi).mean(), psi


def relax(job):
    n, name = job
    seed = 521000+100*n+STARTS.index(name)
    x0 = initial(n, name, seed)
    e_init = potential(x0.ravel())[0]
    fit = minimize(potential, x0.ravel(), method="L-BFGS-B", jac=True,
                   options=dict(ftol=2.e-15, gtol=1.e-7, maxiter=4000, maxls=60, maxcor=12))
    xy = fit.x.reshape(-1, 2)
    xy = xy-xy.mean(0)
    e, g = potential(xy.ravel())
    r = pdist(xy)
    assert abs(np.sum(r**-12-2*r**-6)-e) < 1.e-7 and e <= e_init+1.e-7
    assert np.max(abs(g.reshape(-1, 2).sum(0))) < 1.e-8
    glob, local, psi = order(xy, 1.2)
    row = dict(N=n, start=name, seed=seed, initial=e_init, energy=e,
               excess=(e-n*E0)/np.sqrt(n), global6=glob, local6=local,
               global6_short=order(xy, 1.14)[0], global6_long=order(xy, 1.3)[0],
               min_distance=r.min(), max_force=np.max(abs(g)), iterations=fit.nit,
               success=int(fit.success), gap=0.)
    return row, xy, psi


def self_test():
    assert np.max(abs(np.subtract((A, E0), bulk(128)))) < 1.e-7
    assert potential(np.array([0., 0., 1., 0.]))[0] == -1.
    p = initial(19, "jitter_a", 711).ravel()
    d = np.random.default_rng(678).normal(size=len(p))
    d /= np.linalg.norm(d)
    h = 1.e-6
    fd = (potential(p+h*d)[0]-potential(p-h*d)[0])/(2*h)
    assert abs(fd-potential(p)[1]@d) < 1.e-6
    print("Lattice spacing and bulk energy", A, E0, flush=True)


if __name__ == "__main__":
    self_test()
    with threadpool_limits(1), ThreadPoolExecutor(6) as pool, \
            (HERE/"clusters.csv").open("w", newline="") as fp, \
            (HERE/"positions.csv").open("w", newline="") as pos:
        w = csv.writer(pos)
        w.writerow(["N", "start", "atom", "x", "y", "psi_real", "psi_imag"])
        for n in SIZES:
            batch = list(pool.map(relax, [(n, name) for name in STARTS]))
            best = min(t[0]["energy"] for t in batch)
            if n == SIZES[0]:
                out = csv.DictWriter(fp, fieldnames=batch[0][0].keys())
                out.writeheader()
            for row, xy, psi in batch:
                row["gap"] = (row["energy"]-best)/np.sqrt(n)
                out.writerow(row)
                w.writerows((n, row["start"], i, *xy[i], z.real, z.imag)
                            for i, z in enumerate(psi))
            print(n, best, max(t[0]["max_force"] for t in batch), flush=True)
            fp.flush()
