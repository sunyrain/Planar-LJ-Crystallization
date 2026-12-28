"""Coordinate cross-check of both window tables and several short quotients.
No shared imports from verify_boundary.py. Python standard library only.
"""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
from functools import lru_cache

if not __debug__:
    raise RuntimeError("assertions are required")

U = 10**10
dirs = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
box = [(x,y) for y in range(4) for x in range(4)]
near = [(x,y) for y in (1,2) for x in (1,2)]


def single(occ,x,y):
    if not occ(x,y):
        return True
    u = [occ(x+i,y+j) for i,j in dirs]
    return sum(u)>=2 and sum(i!=j for i,j in zip(u,u[1:]+u[:1]))<=2


def slots():
    t = 0
    for l in (4,5,8):
        def occ(i,n):
            i = (i+6*l)%(42*l)-6*l
            return n>=top and not ((-l if n>=90*l else 0)<i<2*l and 0<=n<120*l)
        def change(i,n):
            i %= 42*l
            return min(20*i,42*l-i)*max(0,min(40*l,n,120*l-n))
        for top in (0,-8):
            seen = set()
            for n in range(top,120*l+3):
                for i in range(42*l):
                    if not occ(i,n):
                        continue
                    assert single(occ,i,n)
                    for j,k in dirs[:3]:
                        if occ(i+j,n+k):
                            t += 1
                            assert abs(change(i,n)-change(i+j,n+k))<=80*l
                    if n==90*l-1 and occ(i+1,n) and not occ(i,n+1) and occ(i+1,n-1):
                        seen.add(i)
            assert {(i%(42*l)) for i in range(-l+1,0)} <= seen
            assert occ(0,60*l) and occ(2*l,59*l)
            assert change(2*l,59*l)-change(0,60*l)==1600*l*l
    print("slot unit pairs",t)


def maps(filename):
    h,v = {},{}
    with Path(__file__).with_name(filename).open(encoding="ascii") as f:
        q = int(next(f))
        for line in f:
            j,t = map(int,line.split())
            if j<=4094:
                h[j+1] = t
            else:
                v[j+1-4095] = t
    return h,v,q


def bits(rect):
    return sum((1<<i)*b for i,b in enumerate(rect))


def price_list(num):
    # All 20 directions are selected here by hand. Each support is a set.
    steps = [(-3,1),(-3,2),(-2,1),(-2,2),(-2,3),(-1,2),(-1,3),
             (0,2),(0,3),(1,1),(1,2),(1,3),
             (2,0),(2,1),(2,2),(2,3),(3,0),(3,1),(3,2),(3,3)]
    def up(q):
        return -((-q*U)//1)
    c = F(num,100)
    h0 = F(866,1000)+F(4244,1000)*(1/c**6-1)
    H = F(561,100000)*h0-F(374,1000)
    K = F(94,1000)-F(2,1000)*h0
    n = F(2389,100000)*h0+F(55,1000)
    r = F(3732,100000)*h0-F(1968,1000)
    local = {}
    for a,b,d in product(range(2),repeat=3):
        local[a,b,d] = up(H*abs(a-b))+up(K*(a-b))+up(n*a*(1-d))+up(r*b*(1-d))

    out = []
    for j,k in steps:
        q = j*j+j*k+k*k
        if j>=0:
            pts = {(x,y) for x,y in box if x<=max(1,j) and y<=max(1,k)}
        elif j+k<=0:
            pts = {(-x-y,y) for x,y in box if x<=max(1,-j-k) and y<=k}
        else:
            pts = {(-x,y+x) for x,y in box if x<=-j and y<=k+j}
        def pos(x,y):
            return box.index((x-min(i for i,t in pts),y))
        full = frozenset(pos(x,y) for x,y in pts)
        a,d = pos(0,0),pos(j,k)
        common = frozenset(pos(x,y) for x,y in dirs if (x-j,y-k) in dirs)
        def term(y):
            return up(F(866,1000*q**3)+F(4244,1000)*(y**-3-F(1,q**3))
                      - F(9,4)*(y**-6-F(1,q**6)))
        fee = adj = term(q*c**2)
        if num==84 and common:
            adj = term(F(159,100)**2 if q==3 else F(977,500)**2)
        out.append((a,d,full,common,up(-F(3134,1000*q**3)),fee,adj))
    return local,out


def exhaust():
    cases = [(maps(s),price_list(num)) for s,num in
             (("general.tsv",90),("connected.tsv",84))]
    results = [[0,0,U],[0,0,U]]
    for mask in product(range(2),repeat=16):
        active = {i for i,b in enumerate(mask) if b}
        left = bits(b for i,b in enumerate(mask) if i%4!=3)
        right = bits(b for i,b in enumerate(mask) if i%4!=0)
        up,down = bits(mask[:12]),bits(mask[4:])
        def occ(x,y):
            return mask[4*y+x]
        for variant,((h,v,mult),(local,terms)) in enumerate(cases):
            if variant and not all(single(occ,x,y) for x,y in near):
                continue
            want = local[mask[0],mask[1],mask[4]]
            for start,end,full,bridge,credit,cost,adj in terms:
                if start in active and not full<=active:
                    if end not in active:
                        want += credit
                    elif bridge & active:
                        want += adj
                    else:
                        want += cost
            have = (h.get(left,0)-h.get(right,0)+v.get(up,0)-v.get(down,0)
                    +mult*(mask[0]-mask[1])*(1-mask[4]))
            assert have>=want
            stat = results[variant]
            stat[0]+=1
            stat[1]+=have==want
            if have>want:
                stat[2]=min(stat[2],have-want)
    assert results==[[65536,5,49995],[17588,5,49997]]
    print("coordinate check",results)


def periods():
    tests = 0
    h,v,_ = maps("general.tsv")
    for p in (1,2,3,4):
        for k in (-2,0,2):
            if abs(k)>=2*p:
                continue
            a = p-k//2
            for w in range(1<<min(9,2*a)):
                @lru_cache(None)
                def occ(i,n):
                    z,b = divmod(i,a)
                    r = n-z*k-(b*k//a)
                    return int(r>=2 or (r>=0 and (w>>(2*b+r))&1))
                m=t=s=0
                for i in range(a):
                    for n in range(-18,19):
                        row = [occ(i+x,n+y) for x,y in box]
                        t += row[0]-row[1]
                        s += (row[0]-row[1])*(1-row[4])
                        if 0<sum(row)<16:
                            assert -17<=n<=17
                            u = bits(z for l,z in enumerate(row) if l%4!=3)
                            r = bits(z for l,z in enumerate(row) if l%4!=0)
                            m += h.get(u,0)-h.get(r,0)+v.get(bits(row[:12]),0)-v.get(bits(row[4:]),0)
                assert t==k and m==0
                assert s==sum(occ(i,n)*(occ(i-1,n+1)-occ(i,n+1))
                              for i in range(a) for n in range(-18,19))
                tests += 1
                occ.cache_clear()
    print("short periodic arrays",tests)


if __name__=="__main__":
    periods()
    exhaust()
    slots()
    print("PASS")
