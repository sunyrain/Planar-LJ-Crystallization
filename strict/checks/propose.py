"""Optional search only. No floating-point decision here enters the proof.
Supply the path of a NEW json file. Coordinate order [all x, all y].
"""
import csv
import json
from collections import defaultdict
from pathlib import Path
import sys

import numpy as np
from threadpoolctl import threadpool_limits

BASE = Path(__file__).resolve().parents[1]
Q = 10**20

def search(p):
    n = len(p)//2
    x,y = p.reshape(2,n)
    u,v = x[:,None]-x,y[:,None]-y
    d = u*u+v*v
    np.fill_diagonal(d,np.inf)
    inv = 1/d
    f = 12*(inv**4-inv**7)
    g = np.r_[(f*u).sum(1),(f*v).sum(1)]
    k = 12*(14*inv**8-8*inv**5)
    def lap(a):
        return np.diag(a.sum(1))-a
    b = lap(k*u*v)
    H = np.block([[lap(f+k*u*u),b],[b,lap(f+k*v*v)]])
    w = np.r_[-y,x]
    H[:n,:n] += 4/n
    H[n:,n:] += 4/n
    H += (4/(w@w))*np.outer(w,w)
    return H,g

def centered(p,H):
    a = [round(x.item()*Q) for x in p]
    n = len(p)//2
    g = [0]*(2*n)
    factor = 12*Q**7 * 10**32
    unit = Q**6
    for i in range(n):
        for j in range(i):
            u,v = a[i]-a[j],a[i+n]-a[j+n]
            d = u*u+v*v
            f = factor*(d**3-unit)
            h = d**7
            x,y = f*u//h,f*v//h
            g[i] += x
            g[j] -= x
            g[i+n] += y
            g[j+n] -= y
    delta = np.linalg.solve(H,np.array(g,dtype=float)*1e-12)
    return [x-round(y.item()) for x,y in zip(a,delta)]

def propose():
    groups = defaultdict(list)
    for path in [BASE.parent/'experiments/positions.csv',BASE/'data/rings.csv']:
        for r in csv.DictReader(path.open()):
            groups[int(r['N']),r.get('start','ring')].append([float(r[k]) for k in ('x','y')])
    results = []
    for (n,tag),group in groups.items():
        p0 = p = np.array(group).T.ravel()
        for _ in range(3):
            H,g = search(p)
            p = p-np.linalg.solve(H,g)
        H,g = search(p)
        ev = np.linalg.eigvalsh(H)
        print(n,tag,ev[0],ev[-1],np.linalg.norm(g),np.linalg.norm(p-p0),flush=True)
        results.append([n,tag,centered(p,H)])
    return results

if __name__=='__main__':
    with threadpool_limits(1):
        with Path(sys.argv[1]).open('x') as f:
            json.dump(propose(),f,separators=(',',':'))
            f.write('\n')
