"""Uniform two-sided angular test over a continuum of masks and cutoffs.
Optional bonds and optional particles may be chosen even independently.
"""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import sys

from exact import A0,A1
from observables import P, EPS
from stationary import Q,centres,BASE

def possibilities(p):
    # Per-site independent superset of all possible neighbour lists.
    n = len(p)//2
    lo = ((F('1.14')*A0-2*EPS)*Q)**2
    hi = ((F('1.30')*A1+2*EPS)*Q)**2
    fixed,extra = ([[] for _ in range(n)] for _ in range(2))
    for i in range(n):
        for j in range(i):
            x,y = p[i]-p[j],p[i+n]-p[j+n]
            d = x*x+y*y
            if d>hi:
                continue
            a,b = x*(x*x-3*y*y),y*(3*x*x-y*y)
            z = (P*(a*a-b*b)//d**3,P*2*a*b//d**3)
            t = fixed if d<lo else extra
            t[i].append(z)
            t[j].append(z)
    choices = []
    for req,opt in zip(fixed,extra):
        assert req
        values = []
        for k in range(len(opt)+1):
            for part in combinations(opt,k):
                m = k+len(req)
                values.append(tuple(sum(c)//m for c in zip(*req,*part)))
        choices.append(values)
    return choices

def side_sets(p,opts,side,low,high):
    n = len(opts)
    sx = sum(p[:n])
    result = []
    for x,values in zip(p[:n],opts):
        t = side*F(n*x-sx,n*Q)
        if t<=low-2*EPS:
            continue
        if t<=high+2*EPS:
            values = values+[(0,0)]
        result.append(values)
    return result

def parameters(p,flip,opts,low=A0/2,high=3*A1/2):
    sides = [side_sets(p,opts,s,low,high) for s in (-1,1)]
    # Adding pi to the right phase reduces the large-angle test to a cone.
    if flip:
        sides[1] = [[(-x,-y) for x,y in group] for group in sides[1]]
    u,v = map(sum,zip(*(values[0] for side in sides for values in side)))
    assert u or v
    eps = (abs(u)+abs(v))*5000000
    assert F(5000000,P)>14*EPS+F(3,P)
    # Project every allowed value onto the proposed axes, with outward errors.
    axes = []
    for side in sides:
        out = []
        for group in side:
            out.append([(u*x+v*y-eps,-v*x+u*y-eps,-v*x+u*y+eps) for x,y in group])
        assert sum(min(z[0] for z in group) for group in out)>0
        axes.append(out)
    return axes

def slope(axes):
    # Smallest admissible 1e-6 multiple for both cone inequalities.
    def valid(k):
        for side in axes:
            for sign in (1,-1):
                if sum(min(k*x-(hi if sign==1 else -lo)*10**6 for x,lo,hi in group)
                       for group in side)<=0:
                    return False
        return True
    a,b = 0,10**6
    assert valid(b)
    while a+1<b:
        mid = (a+b)//2
        if valid(mid):
            b = mid
        else:
            a = mid
    assert valid(b)
    return b

def table():
    output = ['N,start,reverse_right,cone_slope_millionths,fixed_width_slope_millionths']
    for (n,t),p in centres():
        if t!='tilt_30' and (n,t)!=(37,'offset_30'):
            continue
        flip = n>=50 or t=='offset_30'
        opts = possibilities(p)
        k = slope(parameters(p,flip,opts))
        assert k<=(312000 if flip else 14000)
        # One common width. Where the enclosure endpoints are ordered,
        # the classification is constant between consecutive endpoints.
        fixed = ''
        if n<=50:
            sx = sum(p[:n])
            endpoints = {A0/2,3*A1/2}
            for x in p[:n]:
                for sgn in (-1,1):
                    a = abs(F(n*x-sx,n*Q))+sgn*2*EPS
                    if A0/2<a<3*A1/2:
                        endpoints.add(a)
            levels = sorted(endpoints)
            fixed = max(slope(parameters(p,flip,opts,w,w))
                        for w in levels+[(a+b)/2 for a,b in zip(levels,levels[1:])])
        if n==37:
            assert fixed<=(104455 if flip else 5843)
        if n==50:
            assert fixed<=238923
        if n>50:
            assert k<=93000
        print(n,t,flip,k,fixed,flush=True)
        output.append(f'{n},{t},{int(flip)},{k},{fixed}')
    return '\n'.join(output)+'\n'

if __name__=='__main__':
    txt = table()
    path = BASE/'data/cones.csv'
    if sys.argv[1:]==['--write-new']:
        with path.open('x') as f:
            f.write(txt)
    else:
        assert len(sys.argv)==1 and path.read_text()==txt
    print('PASS continuum of cutoffs and masks')
