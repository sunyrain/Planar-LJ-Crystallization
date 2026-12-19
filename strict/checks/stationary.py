"""Exact a posteriori inertia and critical point test. Read the proof in Part II.
Only proposals use floats. All inequalities that can accept a configuration use
integers. Python 3.12, NumPy 1.26.4. Run this file directly or via ../verify.py.
"""
import csv
import json
from pathlib import Path
from fractions import Fraction as F
import sys

import numpy as np
from threadpoolctl import threadpool_limits

if not __debug__:
    raise SystemExit('Enable Python assertions.')

BASE = Path(__file__).resolve().parents[1]
SIZES = (19,37,50,61,75,91,110,127,150,169,217,271,331,397)
RINGS = (50,75,110,150)
TAGS = ('hex','disk','jitter_a','jitter_b','rough_a','rough_b','tilt_15','tilt_25',
        'tilt_30','offset_30','random_a','random_b','aligned_0','aligned_30','centered_30')
Q = 10**20
L = 2**25
M = L**2
EG = 10**40
MAX = (1<<63)-1

def centres():
    a = json.loads((BASE/'data/centres.json').read_bytes())
    keys = [(n,t) for n in SIZES for t in TAGS]+[(n,'ring') for n in RINGS]
    assert [(n,t) for n,t,_ in a]==keys and len(keys)==214
    for n,t,p in a:
        assert len(p)==2*n and all(type(x) is int and abs(x)<=32*Q for x in p)
        yield (n,t),p

def records():
    records = {}
    for path in [BASE.parent/'experiments/positions.csv',BASE/'data/rings.csv']:
        with path.open() as f:
            for row in csv.DictReader(f):
                key = int(row['N']),row.get('start','ring')
                points = records.setdefault(key,[])
                assert int(row['atom'])==len(points)
                points.append(tuple(F(row[k]) for k in ('x','y')))
    assert set(records)=={key for key,_ in centres()}
    for (n,t),points in records.items():
        assert len(points)==n
    return {k:[v for col in zip(*points) for v in col] for k,points in records.items()}

def assemble(p):
    """Return lower energy numerator, absolute gradient bound squared and
    a symmetric integer approximation to M (Hessian + gauge).
    """
    n = len(p)//2
    e = 0
    g = [0]*(2*n)
    a = [[0]*(2*n) for _ in range(2*n)]
    U = Q**6
    gf = 12*Q*U*EG
    hf = 12*Q*Q*U*M
    for i in range(n):
        for j in range(i):
            x,y = p[i]-p[j],p[i+n]-p[j+n]
            d = x*x+y*y
            assert 10000*d>91**2*Q*Q
            d3 = d*d*d
            d6 = d3*d3
            e += (EG*U*(U-2*d3))//d6
            r = gf*(d3-U)
            s = d6*d
            u,v = (r*x)//s,(r*y)//s
            g[i] += u
            g[i+n] += v
            g[j] -= u
            g[j+n] -= v
            f = (d3-U)*d
            k = 14*U-8*d3
            h = s*d
            xx,xy,yy = hf*(f+k*x*x)//h,hf*k*x*y//h,hf*(f+k*y*y)//h
            for l,m,c in ((0,0,xx),(0,n,xy),(n,0,xy),(n,n,yy)):
                a[i+l][i+m] += c
                a[j+l][j+m] += c
                a[i+l][j+m] -= c
                a[j+l][i+m] -= c
    # Positive rank-three gauge; the rotation used here need not be centred.
    w = [-y for y in p[n:]]+p[:n]
    norm = sum(x*x for x in w)
    trans = (4*M)//n
    assert norm>0
    for i in range(2*n):
        c = 4*M*w[i]
        for j in range(2*n):
            a[i][j] += (trans if (i<n)==(j<n) else 0) + (c*w[j])//norm
    return e,sum((abs(x)+n-1)**2 for x in g),a

def propose_factor(a):
    val,vec = np.linalg.eigh(np.array(a,dtype=float)/M)
    b = np.rint(vec*(np.sqrt(abs(val))*L))
    assert np.isfinite(b).all() and abs(b).max() < 2**32
    return b.astype(np.int64),np.where(val<0,-1,1).astype(np.int64)

def check_factor(a,b,sign,divisor=20,extra=0):
    """Verify A/M ~= (B/L) diag(sign) (B/L)^T. All matrix products are
    int64 after checking the absolute-dot bounds with Python integers.
    """
    d = len(a)
    assert d<=800 and len(sign)==d and b.shape==(d,d)
    assert b.dtype==sign.dtype==np.int64 and set(sign.tolist())<={-1,1}
    # Python integer checks certify every partial sum by Cauchy--Schwarz.
    for rows in (b,b.T):
        assert all(sum(x*x for x in row)<=MAX for row in rows.tolist())
    # As a consequence each |b_ij| <= sqrt(MAX), also safe under sign changes.
    gram = b.T.copy() @ b
    model = (b*sign) @ b.T
    assert gram.dtype==model.dtype==np.int64
    # Do not perform any subsequent subtraction or sum in fixed precision.
    lower = min(row[i]-sum(abs(x) for j,x in enumerate(row) if i!=j)
                for i,row in enumerate(gram.tolist()))
    err = max(sum(abs(u-v) for u,v in zip(row,ar)) for row,ar in zip(model.tolist(),a))
    # Four errors per incident pair and <=3n from the gauge per row.
    gap = lower-err-4*d-extra
    bound = max(sum(abs(x) for x in row) for row in a)+4*d
    assert divisor*gap>M and bound+extra<4000*M, (gap/M,bound/M)
    return sign.tolist().count(-1),gap

def run():
    inp = records()
    table = []
    for key,p in centres():
        n,t = key
        dr2 = sum((F(x,Q)-y)**2 for x,y in zip(p,inp[key]))
        assert dr2<F(11,100000)**2
        e,g2,a = assemble(p)
        assert g2*10**30<EG**2, (key,g2)
        k,gap = check_factor(a,*propose_factor(a))
        if t=='tilt_30':
            assert gap*4>M and k==0
        table.append((n,t,k))
        print(n,t,k,'gap (milli) >=',gap*1000//M,'energy floor / 10^22',e//10**18,flush=True)
    return table

def result(table):
    return 'N,start,index\n'+''.join(f'{n},{tag},{k}\n' for n,tag,k in table)

if __name__=='__main__':
    with threadpool_limits(1):
        data = result(run())
    if len(sys.argv)==3 and sys.argv[1]=='--write-new':
        with Path(sys.argv[2]).open('x') as f:
            f.write(data)
    else:
        assert len(sys.argv)==1 and data==(BASE/'data/index.csv').read_text()
        print('PASS critical points and inertia')
