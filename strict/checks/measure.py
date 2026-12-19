"""Certified enclosures for one measured list, in the frame supplied by the user.
Energy is computed under the full pair model, with unit well depth. Example:
python -B checks/measure.py ../experiments/positions.csv --size 37 --start offset_30 --error 0.04
"""
import argparse
import csv
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

from exact import A0,A1,bounds,ceil,floor
from noise import axis,options,parts,order_bounds,valid
from stationary import Q

if not __debug__:
    raise SystemExit("Enable Python assertions.")

def read_points(path,size=None,start=None):
    points=[]
    keys=set()
    with path.open(encoding='utf-8-sig',newline='') as f:
        rows=csv.DictReader(f)
        if not {'x','y'}<=set(rows.fieldnames or []):
            raise ValueError('Expected a CSV header including x,y.')
        for row in rows:
            key=(int(row['N']) if 'N' in row else None,row.get('start'))
            if (size is not None and size!=key[0]) or (start is not None and start!=key[1]):
                continue
            keys.add(key)
            points.append((F(row['x']),F(row['y'])))
    if not points:
        raise ValueError('No matching coordinates.')
    if len(keys)!=1:
        raise ValueError('Select exactly one group with --size and --start.')
    count=next(iter(keys))[0]
    if count is not None and count!=len(points):
        raise ValueError('Particle count disagrees with column N.')
    return points

def place(points,spacing,error):
    """Enclose the rescaled coordinates after a common translation.
    The optional spacing is the lattice spacing expressed in input units.
    """
    if not points or error<0 or (spacing is not None and spacing<=0):
        raise ValueError('Expected points, nonnegative error and positive spacing.')
    lo,hi=(F(1),F(1)) if spacing is None else (A0/spacing,A1/spacing)
    center=[]
    maximum=F(0)
    for p in points:
        cost=F(0)
        row=[]
        for t,t0 in zip(p,points[0]):
            a,b=(t-t0)*lo*Q,(t-t0)*hi*Q
            m=floor((a+b+1)/2)
            cost+=max(abs(a-m),abs(b-m))
            row.append(m)
        maximum=max(cost,maximum)
        center.append(row)
    return [v for col in zip(*center) for v in col],ceil(maximum+A1*error*Q)

def energy(p,delta):
    """All-pairs range. Exact monotonicity on either side of the well."""
    n=len(p)//2
    unit=10**22
    low=high=0
    scale=Q**6
    def value(a):
        b=a**6
        return (unit*scale*(scale-2*b))//(b*b)
    for i in range(n):
        for j in range(i):
            x,y=p[i]-p[j],p[n+i]-p[n+j]
            r=isqrt(x*x+y*y)
            l,h=r-2*delta,r+1+2*delta
            if l<=0:
                raise ValueError('The coordinate enclosures do not ensure positive separation.')
            a,b=value(l),value(h)
            low+=-unit if l<=Q<=h else min(a,b)
            high+=max(a,b)+1
    return F(low,unit),F(high,unit)

def tilt(p,delta,opts,flip,widths):
    sets=parts(p,delta,flip,100*widths[0],100*widths[1])
    uv=axis(p,opts,flip)
    # Every reported angle has passed the cone test. No monotonicity is needed.
    for k in range(1,30):
        if valid(uv,sets,opts,k):
            return 30-k if flip else k
    return None

def measure(points,spacing=None,error=F(0),cutoffs=(F('1.14'),F('1.30')),
            widths=(F('0.5'),F('1.5'))):
    if not 0<cutoffs[0]<=cutoffs[1] or not 0<=widths[0]<=widths[1]:
        raise ValueError('Invalid cutoff or strip endpoints.')
    p,delta=place(points,spacing,error)
    e=energy(p,delta)
    opts=options(p,delta,100*cutoffs[0],100*cutoffs[1],general=True)
    l,g=order_bounds(opts,h=12)
    bl=tilt(p,delta,opts,True,widths)
    bh=tilt(p,delta,opts,False,widths)
    assert bl is None or bh is None or bl<bh
    return e,l,min(F(1),g),bl,bh

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('csv',type=Path)
    parser.add_argument('--size',type=int,help='select value in N column')
    parser.add_argument('--start',help='select value in start column')
    parser.add_argument('--spacing',type=F,help='a* in input units, e.g. pixels. Default: original model units')
    parser.add_argument('--error',type=F,default=F(0),help='per-site Euclidean error as a fraction of a*')
    parser.add_argument('--cutoffs',type=F,nargs=2,default=(F('1.14'),F('1.30')),metavar=('MIN','MAX'))
    parser.add_argument('--widths',type=F,nargs=2,default=(F('0.5'),F('1.5')),metavar=('MIN','MAX'))
    args=parser.parse_args()
    try:
        points=read_points(args.csv,args.size,args.start)
        e,l,g,bl,bh=measure(points,args.spacing,args.error,args.cutoffs,args.widths)
    except (OSError,ValueError,ZeroDivisionError,TypeError) as exc:
        parser.error(str(exc))
    a,b=bounds(*e,12)
    print('Particle count',len(points))
    print('Model energy in ['+a+', '+b+']')
    print('Local order L >=',bounds(l,l,8)[0])
    print('Global order G <=',bounds(g,g,8)[1])
    if bl is None and bh is None:
        print('Side angle not certified. Either side may have zero signal.')
    else:
        print('Side angle in degrees',str(bl)+' <' if bl is not None else '0 <=',
              'beta','< '+str(bh) if bh is not None else '<= 30')
    print('Applies to the supplied frame and uncertainty ranges. No optimality or dynamical claim.')

if __name__=='__main__':
    main()
