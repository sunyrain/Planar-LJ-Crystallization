"""Part XXVI. A half-turn controlled by the three or four highest sites.

Coordinates are in thousandths, scores in millionths. All boxes are
closed. A failed witness causes subdivision, never a rejection.
"""
from collections import Counter
from fractions import Fraction as F
from math import isqrt

from opposed import kernel

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def table():
    price = [0]*4500
    for i in range(855,4500):
        lo,hi = F(i,1000),F(i+1,1000)
        value = kernel(lo,hi,i<1310)
        if i==1309:
            value = min(value,kernel(hi,hi,False))
        price[i] = max(0,int(value*10**6))
    # A minorant increasing through 1060 and decreasing thereafter.
    for i in range(1059,854,-1):
        price[i] = min(price[i],price[i+1])
    for i in range(1061,4500):
        price[i] = min(price[i],price[i-1])
    return price


def arc(l,u):
    """Exact range of distance to 4000 Z on an interval."""
    r = l%4000
    end = r+u-l
    t = end%4000
    x,y = min(r,4000-r),min(t,4000-t)
    return (0 if end>=4000 else min(x,y),
            2000 if r<=2000<=end or end>=6000 else max(x,y))


def clear(X,H,i,j):
    # Depths are in ascending order. Test the largest possible distance.
    gap = arc(X[i][0]-X[j][1],X[i][1]-X[j][0])[1]
    return gap*gap+(H[i][1]-H[j][0])**2>880**2


phases = [0]+[(2*i+1)*step for step in (2000,1000,500,250,125)
             for i in range(2000//step)]
assert sorted(phases)==list(range(0,4000,125))


def proven(X,H,price):
    pairs = [(X[i][0]+X[j][0],X[i][1]+X[j][1],
              H[i][0]+H[j][0],H[i][1]+H[j][1],1 if i==j else 2)
             for i in range(len(X)) for j in range(i+1)]
    for phase in phases:
        # All omitted sites are at least as deep as the last one retained.
        level = max(0,855-H[-1][0])
        rays = []
        for a,b,c,d,m in pairs:
            l,u = arc(a-phase,b-phase)
            if l<855:
                level = max(level,1+isqrt(855**2-l*l)-c)
            rays.append((l,u,c,d,m))
        for y in (level,level+100,level+200):
            total = 0
            for l,u,c,d,m in rays:
                # The two closest horizontal images have offsets t,4000-t.
                low = isqrt(l*l+(c+y)**2)
                high = isqrt(u*u+(d+y)**2)
                assert 855<=low<=high<4500
                total += m*min(price[low],price[high])
                far = isqrt((4000-l)**2+(d+y)**2)
                if far<4500:
                    total += m*price[far]
                if total>=2310000:
                    return True
    return False


def verify(X,H,price,counts):
    n = len(X)
    counts['visits'] += 1
    H = H.copy()
    for i in range(2,n):
        H[i] = (max(H[i][0],H[i-1][0]),H[i][1])
    for i in range(n-2,0,-1):
        H[i] = (H[i][0],min(H[i][1],H[i+1][1]))
    # Twice the third depth minus the second is below 855.
    H[2] = (H[2][0],min(H[2][1],(855+H[1][1]+1)//2))
    H[1] = (max(H[1][0],2*H[2][0]-855),H[1][1])
    if any(a>b for a,b in H) or any(not clear(X,H,i,j)
                                    for i in range(1,n) for j in range(i)):
        counts['empty'] += 1
        return
    # Ties prefer the lower index and then the horizontal coordinate.
    width,i,j = max((b-a,-i,-j) for j,L in enumerate((X,H))
                    for i,(a,b) in enumerate(L))
    if width<=600 and proven(X,H,price):
        counts[n] += 1
        return
    if n==3 and width<=70:
        counts['extensions'] += 1
        verify(X+[(0,4000)],H+[(0,1100)],price,counts)
        return
    assert width>1,(X,H)
    i = -i
    a,b = (X,H)[-j][i]
    mid = (a+b)//2
    for child in ((a,mid),(mid,b)):
        U,V = X.copy(),H.copy()
        (U,V)[-j][i] = child
        verify(U,V,price,counts)


if __name__=="__main__":
    counts = Counter()
    verify([(0,0),(0,2000),(0,4000)],[(0,0),(0,428),(0,642)],table(),counts)
    print("Half-turn cover",counts)
    assert counts=={'visits':51975,'empty':6059,'extensions':1252,3:2650,4:16653}
