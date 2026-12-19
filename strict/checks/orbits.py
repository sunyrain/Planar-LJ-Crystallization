"""Prove equality or distinction of the finitely many certified critical orbits."""
from collections import Counter
import csv
from fractions import Fraction as F
from pathlib import Path
import sys

from stationary import BASE,Q,SIZES,centres

def centered(p):
    n = len(p)//2
    u,v = sum(p[:n]),sum(p[n:])
    return [(n*x-u,n*y-v) for x,y in zip(p[:n],p[n:])]

def norm(p):
    return p[0]**2+p[1]**2

def match(x,y):
    # Test a permutation plus a rational similarity. Its orthogonal part
    # fits within 3e-13 after separately verifying the norm difference.
    assert len(x)==len(y)
    n = len(x)//2
    X,Y = centered(x),centered(y)
    assert abs(sum(map(norm,X))-sum(map(norm,Y)))*10**13<(n*Q)**2
    u,v = max(X,key=norm)
    s = n*Q//8
    grid = {(a//s,b//s):i for i,(a,b) in enumerate(X)}
    assert len(grid)==n
    for h,k in Y:
        d = h*h+k*k
        if d==0 or abs(d-u*u-v*v)>s*s:
            continue
        for e in (1,-1):
            a,b = u*h+e*v*k,v*h-e*u*k
            assert a*a+b*b==(u*u+v*v)*d
            mapping = []
            residual = 0
            for j,l in Y:
                xx,yy = a*j-b*l*e,b*j+a*l*e
                i0,i1 = xx//(d*s),yy//(d*s)
                hits = [grid[i,j] for i in range(i0-1,i0+2)
                        for j in range(i1-1,i1+2) if (i,j) in grid]
                if len(hits)!=1:
                    break
                r = hits[0]
                mapping.append(r)
                residual += (xx-d*X[r][0])**2+(yy-d*X[r][1])**2
            if sorted(mapping)==list(range(n)) and residual*10**26<(n*Q*d)**2:
                return True
    return False

def rows(name):
    with (BASE/'data'/name).open() as f:
        return list(csv.DictReader(f))

def classes():
    p = dict(centres())
    idx = {(int(r['N']),r['start']):int(r['index']) for r in rows('index.csv')}
    energy = {(int(r['N']),r['start']):(F(r['E_lo']),F(r['E_hi'])) for r in rows('critical.csv')}
    assert p.keys()==energy.keys()==idx.keys()
    out = ['N,rank,index,representative,records,energy_lo,energy_hi']
    allcounts = Counter()
    alltags = Counter(idx.values())
    for n in SIZES:
        reps = []
        for key in sorted([k for k in p if k[0]==n],key=energy.get):
            lo,hi = energy[key]
            assert lo<=hi
            if not reps or lo>energy[reps[-1][0]][1]:
                reps.append([key])
            else:
                rep = reps[-1][0]
                assert idx[rep]==idx[key]
                assert match(p[rep],p[key]), (rep,key)
                reps[-1].append(key)
        assert idx[reps[0][0]]==0
        for i,group in enumerate(reps,1):
            r = group[0]
            allcounts[idx[r]] += 1
            row = [n,i,idx[r],r[1],' '.join(k[1] for k in group)]
            lo,hi = energy[r]
            from exact import bounds
            row.extend(bounds(lo,hi,20))
            out.append(','.join(map(str,row)))
        print(n,len(reps),dict(Counter(idx[g[0]] for g in reps)))
    print('orbits',allcounts,'records',alltags)
    assert allcounts=={0:136,1:8,2:3} and alltags=={0:203,1:8,2:3}
    return '\n'.join(out)+'\n'

if __name__=='__main__':
    txt = classes()
    f = BASE/'data/classes.csv'
    if sys.argv[1:]==['--write-new']:
        with f.open('x') as out:
            out.write(txt)
    else:
        assert len(sys.argv)==1 and f.read_text()==txt
    print('PASS critical orbits')
