"""Independent rational checks for the angular packing, short edges and frozen moments."""
import json
from fractions import Fraction as F
from pathlib import Path
from math import comb,isqrt

from exact import C0,ROOT3,check_scales,machin,bounds

if not __debug__:
    raise SystemExit('Enable assertions.')

ROOT = Path(__file__).resolve().parents[2]
RINGS = ROOT/'lean/RealProofs/rings.json'
PIlo,PIhi = machin()
b0,b1=(x/2 for x in ROOT3)

def cubic(c,l,h,parts):
    """Positive Bernstein coefficients via endpoint values and derivatives."""
    a,b,c,d=c
    def value(x):
        return (a-c)+((b-3*d)+(2*c+4*d*x)*x)*x
    def slope(x):
        return (b-3*d)+(4*c+12*d*x)*x
    width=(h-l)/parts
    assert width>0
    for i in range(parts):
        left=l+i*width
        right=left+width
        assert min(value(left),value(left)+width*slope(left)/3,
                   value(right)-width*slope(right)/3,value(right))>=0

def inner_arc(l,h,t):
    # Work in integer radial units. Width q = tan(phi/2) rounded down to 7 decimal places.
    num=lambda r: 50000**2-(r-t)**2
    den=lambda r: (r+t)**2-50000**2
    if min(num(l),num(h))<=0:
        return F()
    assert l<=h and min(den(l),den(h))>0
    scale=10**7
    q=F(min(isqrt(num(r)*scale**2//den(r)) for r in (l,h)),scale)
    assert 0<=q<=1
    assert all(q*q*den(r)<=num(r) for r in (l,h))
    return q

def summed(circles,l,h):
    out=[0]*4
    scale=10**25
    for t,a,b,c,d in circles:
        q=inner_arc(l,h,t)
        if not q:
            continue
        cs=(1-q*q)/(1+q*q)
        sn=2*q/(1+q*q)
        assert sn*sn+cs*cs==1
        # 8 terms, alternating with a negative last term.
        atan=sum((-1)**k*q**(2*k+1)/(2*k+1) for k in range(8))
        vec=2*a*atan,b*sn,c*sn*cs,d*(3*sn-4*sn**3)/3
        for k,v in enumerate(vec):
            out[k]+=v*scale//10**11
        out[0]-=3  # signed Chebyshev rounding losses
    return tuple(F(v,scale) for v in out)

def arcs():
    circles,rad=json.loads(RINGS.read_text())
    assert len(circles)==69 and len(rad)==561 and (rad[0],rad[-1])==(100000,1100000)
    assert all(type(v) is int for v in rad)
    for row in circles:
        assert len(row)==5 and all(type(t) is int for t in row)
        assert row[0]>0 and row[1]>=0
        cubic(row[1:],F(-1),F(1),16)
    beta=F(107,40)
    p=F('0.72')
    for lo,hi in zip(rad,rad[1:]):
        assert lo<hi
        P=summed(circles,lo,hi)
        l,h=F(lo,100000),F(hi,100000)
        for r in (l,h):
            q=[v*l**12*(13*r-12*l) for v in P]
            q[0]+=r*(beta-2*r**6)
            q[1]+=p*(beta-r**6)
            cubic(q,F(-1),min(F(1),h/2),4)
    remaining=PIhi*F(sum(row[1] for row in circles),10**11)-sum(summed(circles,100000,100000))
    assert remaining<F('3.14')
    tail=(2+p/11)*2/F('10.5')**4
    print('69 nonnegative densities, 560 radial bands, 1120 endpoint cubics')
    print('fixed-neighbour budget, outer tail, total',*[bounds(x,x,12) for x in (remaining,tail,remaining+tail)])
    assert tail<F('0.00035') and remaining+tail<F('3.138257')
    for s,target in [('0.82332',F(1,1000)),('0.85715',F('-3.363'))]:
        v=C0/F(s)**6
        assert v>=beta
        U=v*(F('1.72')*v-F('2.72')-F('3.138257'))
        assert U>target
        print(f'for s <= {s}: beta >=',bounds(v,v,9)[0], 'U >',bounds(U,U,9)[0])

def short():
    # r in [1,1.31], test (D-c*r)*r**8+36*(r-1)**2 on a uniform partition.
    c=F('0.44356')
    coef=[F(36),F(-72),F(36)]+[F()]*5+[F('0.445'),-c]
    assert len(coef)==10
    count=0
    low=1
    for k in range(3100):
        x=1+F(k,10000)
        y=F(1,10000)
        a=[y**j*sum(comb(i,j)*coef[i]*x**(i-j) for i in range(j,10)) for j in range(10)]
        for i in range(10):
            b=sum(a[j]*F(comb(i,j),comb(9,j)) for j in range(i+1))
            low=min(low,b)
            count+=1
    assert low>F(1,10**7)
    print('short-edge polynomial:',count,'positive Bernstein coefficients, min >',bounds(low,low,11)[0])
    assert F(89,262)<c<F('0.445')

def slopes():
    def weight(n):
        if not n:
            return 0
        if n==1:
            assert 1-(C0-1)**2 < F('0.99629')
            return 996290000000
        return (1061*(2000*n**3-1061)*10**6)//n**6+1
    v=[-5,-1,0,1,5]
    sums=[sum(abs(5*(2*i+j)+s*j)*weight(i*i+i*j+j*j)
              for i in range(-32,33) for j in range(-32,33)) for s in v]
    assert sums==[51607684088520,49975667858328,49655206967980,49975711924264,51607904418200]
    for i in range(4):
        x,y=F(v[i],5),F(v[i+1],5)
        a,b=F(sums[i],10**13),F(sums[i+1],10**13)
        B=(b-a)/(y-x)
        A=a-B*x
        assert A*A+3*B*B<F('4.9733')**2
    assert 8*F('2.122')/b0**5<36
    M=(F('4.9733')+F(12,32**3))/(4*b0)
    assert M<F('1.4358')
    c6_upper=F('0.084641')
    assert F(1,4)+(PIhi/3-b0)**2 < (2*PIlo*c6_upper)**2
    assert F('1.4358')*c6_upper<F(35,288)
    assert F(1,3)-F('1.4358')*(1-b0)>F('0.1409726')
    print('five slope checks, extremal radius <',bounds(M,M,10)[1])

if __name__=='__main__':
    check_scales()
    arcs()
    short()
    slopes()
