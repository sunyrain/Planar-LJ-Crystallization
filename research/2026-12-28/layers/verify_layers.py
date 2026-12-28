"""Rational audit for Nested Returns on Periodic Crystal Slopes.
Run python -I -B verify_layers.py with Python 3.10 or later. Standard library.
No optimization package, input files, random samples or floating point.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import gcd
if not __debug__:
    raise RuntimeError("assertions are required")

lo,hi = F('.98'),F('1.02')
u,alpha,A = F('.0202'),F('1.060911'),F('1.061')
a,C,L = F('.932'),F('5.8'),73
c,d = F('.34'),F('.75')
R = 80
scale = 10**12

def ce(x):
    return -((-x.numerator)//x.denominator)

def upper(x):
    return ce(scale*x)

def sec(y):
    return 2*A*sum(a**(-j)*y**(j-4) for j in (1,2,3))

def tail(R,p):
    """One from each opposite pair, integral outside centered cells."""
    return F(22,7)*(1+F(1,R))**p/(F('.866')*(p-2)*(R-1)**(p-2))

def packing(x):
    w=x/lo-F(1,2)
    return 4*A/lo**6*w**(-4)

def prelim():
    assert F('.866')**2<F(3,4)
    assert (hi**2-1)/2==u
    assert a<1-F(10,3)*u and 16/(3*a)<C
    assert 48*A/a**5<L and sec(d*d)<26
    assert 12*A*u*F(5,3)<F('.43')
    assert 2*alpha-alpha**2>F('.996')
    assert 2*F('1.060912')-F('1.060912')**2>F('.996')
    # Short-bond remainder about one as a function of squared length.
    x=hi**2
    assert 120*x**3<336*alpha and 24*x**3<84*alpha
    U=lambda y:alpha**2/y**6-2*alpha/y**3
    v=4*(U(x)-U(F(1))-6*(alpha-alpha**2)*(x-1))/(x-1)**2
    print("unit gain, lower in millionths",v*10**6//1)
    assert v>37
    assert 4*lo**2-hi**2>F('1.673')**2
    assert 2*lo*(1-(F('.048')*3/2)**2/2)>F('1.954')
    # Geometry and the nonlocal tail.
    assert F('3.38')**2*4<3*4**2
    assert c*(18-2)-2*hi==F('3.4')
    assert (F('3.4')/lo-F(1,4))>F('3.21')
    assert 4*A/lo**6<F('4.8')
    far=F('4.8')/F('3.21')**4*(F(1,16)+F(1,24))
    assert far<F('.005')
    print("far price per column, upper in millionths",ce(far*10**6))
    # Truncated proxy for a long nonunit pair has negative energy.
    assert 2*alpha-A**2/27>F('.43')

def crossings(i,k,t):
    g=gcd(i,k)
    return F(4*t*t-10*t+6*g*g,16*t)

def good_y(t,z):
    return max(d*d,a-6*C*u*u*z)

def directions(N):
    # t=(i-k/2)^2+3k^2/4=(k-i/2)^2+3i^2/4
    m=ce(F(1155,1000)*N)
    for k in range(m+1):
        for i in range(-m,m+1):
            t=i*i-i*k+k*k
            if 1<t<=N*N and (k or i>0):
                yield i,k,t

def reprice():
    b=0
    counts={}
    for i,k,t in directions(8):
        z=crossings(i,k,t)
        y=t*good_y(t,z)
        if t==3:y=F('1.673')**2
        if t==4:y=F('1.954')**2
        if y>=36:continue
        assert y**3>A
        b+=upper(2*F('1.060912')/y**3-alpha**2/y**6)
        counts[t]=counts.get(t,0)+1
    b+=upper(packing(F(6)))
    print("base shells",sorted(counts.items()))
    print("new interior price in trillionths",b)
    assert b<487000000000


def interior():
    totals=[0]*9
    n=0
    for i,k,t in directions(R):
        n+=1
        z=crossings(i,k,t)
        assert 0<z<=F(t,4)
        y=good_y(t,z)
        m=F(L,t**3)
        v=2*C*z*sec(y)/t**3
        w=(1+F(3*k,2))*u*u
        h=(3+F(3*abs(i),2))*u*u
        triples=((1,0,i*(i-k)),(1,1,i*k),(0,1,k*(k-i)))
        assert sum(s*s for x,j,s in triples)==t*t
        assert 3*sum(abs(s) for x,j,s in triples)<=5*t
        price=12*A*u/t**4
        fw=price*sum(abs((k-j)*s) for x,j,s in triples)
        fh=price*sum(abs((i-x)*s) for x,j,s in triples)
        b=max(0,i-k,-i)
        extra=F('.43')*b/t**3
        terms=(m,v,w*m,w*v,h*m,h*v,fw,fh,extra)
        totals=[x+upper(y) for x,y in zip(totals,terms)]
    print("oriented directions",n)
    print("mean variance MW VW MI VI FW FI omitted-linear")
    print("through 80 in trillionths",*totals)
    assert F('1.155')**2*3>=4
    assert F(L,R**2)+C*26/2<77
    assert F('1.155')*F(3,2)+F(3,R)<F('1.78')
    assert F('.43')*(F('1.155')+F(1,R))<F('.51')
    err=upper(77*tail(R,4))
    cross=upper(77*u*u*F('1.78')*tail(R,3)+F('.51')*tail(R,5))
    short=upper(F('.43')*tail(R,5))
    print("tails B, W or I, omitted-linear",err,cross,short)
    p,q,r,s,t,v,w,h,f=totals
    ans=(p+q+err,r+s+w+cross,t+v+h+cross+f+short)
    print("interior costs B W I in trillionths",*ans)
    assert ans[0]<29*scale and ans[1]<116*10**9 and ans[2]<250*10**9
    return ans

# The short detours of [G], Section 626.
P0,P1=F('3.14159265358979'),F('3.14159265358980')
def atan(q,n):
    return sum(F((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(n))

assert P0<16*atan(5,14)-4*atan(239,5)
assert P1>16*atan(5,15)-4*atan(239,4)
MUL=10**8
@lru_cache(None)
def part(degree,twice):
    angle=degree*P1/180+F(24*twice,1000)
    if angle>=P0:return -102*MUL//100
    term=v=F(1)
    for j in range(1,14):
        term*=-angle**2/((2*j)*(2*j-1))
        v+=term
    return (MUL*min(lo*v,hi*v)).__floor__()

def detour(j,k,t):
    steps=[60]*(k+t)+[0]*(j-t)+[-60]*t
    clock=[0]
    for p,q in zip(steps,steps[1:]):
        clock.append(clock[-1]+2+(p!=q))
    errs=[abs(2*x-clock[-1])+1 for x in clock]
    return max(0,max(sum(part(abs(p-u),e) for p,e in zip(steps,errs))
                      for u in range(0,61,5)))


def blocked():
    B,K=8,10
    table={}
    outside=0
    count=0
    for j in range(1,R+1):
        for k in range(R+1):
            t=j*j+j*k+k*k
            if t<=1 or t>R*R:continue
            unit=c*c*t
            factor=2 if k else 1
            high=0
            envelope=[]
            for m in range(j):
                if t<25**2:
                    y=max(unit,F(detour(j,k,m)**2,MUL**2))
                    count+=1
                else:
                    y=unit
                assert y>F('1.59')**2
                price=max(0,upper(factor*2*A*(1/y**3-F(1,t**3))))
                high=max(high,price)
                envelope.append(high)
                if m<B and k<=K:
                    for z,val in enumerate(envelope):
                        key=m,k,z
                        table[key]=table.get(key,0)+val
                else:
                    outside+=high
    @lru_cache(None)
    def best(m,z,i):
        if m==B:return 0,()
        choices=[]
        for x in range(max(1,z),K+B+1):
            l=m if x>z else i
            val=sum(table[m,k,min(m,max(0,x-k))] for k in range(K+1)
                    if k>=x-(m-l))
            p,more=best(m+1,x,l)
            choices.append((val+p,(x,)+more))
        return max(choices)
    inside,record=best(0,0,0)
    distant=upper(2*A/c**6*tail(R,5))
    print("short detours",count,"states",best.cache_info().currsize,"record",record)
    print("blocked in trillionths",inside,outside,distant)
    b=inside+outside+distant
    assert b<410*10**9
    return b

def bridge_check():
    seen=0
    for a0 in range(21):
        for b0 in range(21):
            total=sum(min(j*b0,k*a0)-j*k for j in range(1,a0)
                      for k in range(1,b0))
            assert 12*total==a0*a0*b0*b0-a0*a0-b0*b0+gcd(a0,b0)**2
            seen+=1
    print("bridge checks",seen)

def main():
    prelim()
    bridge_check()
    reprice()
    b,w,f=interior()
    q=blocked()
    print("rounded allowances per W, I",F('.121'),F('.660'))
    assert w+5*10**9<121*10**9 and f+q<660*10**9
    assert 996-660>330
    assert 88063*(320-40)+54057*(320-200)>0
    assert 88063+54057-121000>21000
    print("PASS")

if __name__=='__main__':main()
