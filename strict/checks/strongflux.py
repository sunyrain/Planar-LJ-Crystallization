"""Independent sharper witness adapted from calculations/flux.py (CC BY 4.0). Python 3.12, python-flint 0.9.0."""
from flint import fmpz_mpoly_ctx
from math import comb
from itertools import product
from fractions import Fraction as Q
if not __debug__:
    raise SystemExit("Keep assertions enabled")
import sys
ANALYTIC = '--boxes-only' not in sys.argv
ctx=fmpz_mpoly_ctx.get(('t','u','v'))
t,u,v=ctx.gens()


def poly(caps):
    # CN/CD times min(36,36+60*(r-1)) suffices in the central cube.
    r=[t+1,u+1,v+1]
    f=[1-5*(x-1)-coef*(x-1)**2 for x,coef in zip(r,caps)]
    g=[(36+((60 if caps[i]==LOWER else 0)*(r[i]-1)))*(r[i]-1)**2*(r[(i+1)%3]*r[(i+2)%3])**8 for i in range(3)]
    p=0
    for i in range(3):
        j,k=(i+1)%3,(i+2)%3
        x,y,z=r[i],r[j],r[k]
        h=z**2-x**2-y**2
        p+=f[i]**2*(x*y*z)**16
        p+=f[i]*f[j]*z**16*((x*y)**11*h**5-5*(x*y)**13*h**3+5*(x*y)**15*h)
    return (CN*sum(g))**2-CD**2*p
def ortho(arr,deg):
    # (1+x)^deg p(x/(1+x)) along the first index, then cycle axes.
    tab=[[comb(deg-i,k-i) for k in range(i,deg+1)] for i in range(deg+1)]
    res={}
    for (i,j,k),a in arr.items():
        for n,b in enumerate(tab[i],i):
            z=(j,k,n)
            res[z]=res.get(z,0)+a*b
    return res

def prove(d):
    e=d
    for _ in range(3):
        e=ortho(e,max(q[0] for q in e))
    assert len(e)==35721 and min(e.values())>0
    return 1

def central():
    total=0
    for a,b,c in product((-1,1),repeat=3):
        if b>c:continue
        caps=tuple(LOWER if h<0 else UPPER for h in (a,b,c))
        s=[(tuple(map(int,k)),int(x)) for k,x in poly(caps).to_dict().items()]
        m=max(sum(k) for k,x in s)
        assert len(s)==13792 and min(sum(k) for k,x in s)==4 and m==52
        print("terms",len(s),flush=True)
        l=tuple((-29 if h==-1 else 24) for h in (a,b,c))
        d={(i+j+k-4,j,k):v0*l[0]**i*l[1]**j*l[2]**k*200**(m-i-j-k)
            for (i,j,k),v0 in s}
        n=prove(d)
        total+=n
        print("octant",a,b,c,n,flush=True)
    assert total==6
    print("PASS",total,flush=True)
# All geometric interval endpoints represent integers divided by S.
from functools import lru_cache
from math import isqrt
CN=26
CD=9
LOWER=107
UPPER=28
HULL=10284
S=10**14
U=S//10000
R=[x*U for x in [11200,13000,13100,15000,18300,18500,18700,19000,19200,19400,19600,20000,20200,20400,20700,21000,22400]]
V=[x*U for x in [-32,-5700,-5810,-7713,-7713,-3700,-800,3300,5500,7000,7713,7713,7000,5600,2900,0,0]]
assert R[2]==13100*U and len(R)==len(V)
def maximum(a):return max(abs(a[0]),abs(a[1]))
def mul(a,b):
    c=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]]
    return min(c)//S,-((-max(c))//S)
def W(x):
    if x>13100*U:return 4450*U
    return (32 if x<9300*U else 36)*(x-S)**2*S**7//x**8
def par(x):
    return S-5*(x-S)-(LOWER if x<S else UPPER)*(x-S)**2//S
def lin(k,x):
    return V[k]+(V[k+1]-V[k])*(x-R[k])//(R[k+1]-R[k])
@lru_cache(200000)
def ranges(a,b,k):
    if k<0:
        u,v=par(a),par(b)
        F=(min(u,v)-1, max(u,v, (S+(25*S+4*LOWER-1)//(4*LOWER) if 2*LOWER*a<=(2*LOWER-5)*S<=2*LOWER*b else 0)))
    else:
        u,v=lin(k,a),lin(k,b)
        F=(min(u,v),max(u,v)+1)
    if a<=S<=b:return F,0
    # Use a one-sided value at endpoints where the lower estimate changes.
    if k>=2:return F,4450*U
    if b<=9300*U:return F,32*(b-S)**2*S**7//b**8
    return F,min(W(a),W(b))
def boxline(a,b,k,d=0):
    f,w=ranges(a,b,k)
    if k<0:
        ok=CD*maximum(f)-CN*w<=CD*HULL*U
    else:
        ok=2*(CN*w-CD*maximum(f))>=CD*HULL*U
    if ok:return 1
    assert d<24,(a/S,b/S,k,f,w)
    m=(a+b)//2
    return boxline(a,m,k,d+1)+boxline(m,b,k,d+1)

def cheb(x):
    return (16*x**5-20*x**3*S**2+5*x*S**4)//S**4
def cos5(lo,hi):
    lo=max(-S,lo)
    hi=min(S,hi)
    if lo>hi:return -S,S
    p,q=cheb(lo),cheb(hi)
    a,b=min(p,q),max(p,q)+1
    # interior extrema of T5 at +- (sqrt(5) +- 1)/4
    for z,v in ((80901699437494,-S),(30901699437494,S),(-30901699437495,-S),(-80901699437495,S)):
        if lo<=z+1 and hi>=z:
            a,b=min(a,v),max(b,v)
    return a,b

def cs(A,B,C):
    # included angle of the two short sides, opposite longest side
    a,b=A;c,d=B;e,h=C
    return cos5((a*a+c*c-h*h)*S//(2*a*c),-((e*e-b*b-d*d)*S//(2*b*d)))
def cl(A,C,B):
    # included angle of one short and one long side
    a,b=A;c,d=B;e,h=C
    def ang(x,y,z):
        return (x*x+z*z-y*y)*S//(2*x*z)
    lo=min(ang(a,d,e),ang(b,d,e))
    if a*a<=e*e-d*d<=b*b:
        lo=isqrt((e*e-d*d)*S**2//(e*e))
    hi=max(ang(a,c,h),ang(b,c,h))+1
    return cos5(lo,hi)
def solve(X,Y,Z,k,dep=0):
    if X[0]>Y[1] or X[1]+Y[1]<Z[0]:return 1
    if ANALYTIC and k in (3,10) and min(X[0],Y[0])>=9700*U and max(X[1],Y[1])<=10200*U:
        return 1 # analytic estimate for the two constant long-side pieces
    x,w=ranges(*X,-1);y,u=ranges(*Y,-1);z,v=ranges(*Z,k)
    budget=CN*(w+u+v)
    if CD*(maximum(x)+maximum(y)+maximum(z))<=budget:return 1
    top=maximum(x)**2+maximum(y)**2+maximum(z)**2
    top-=2*S*(mul(mul(x,y),cs(X,Y,Z))[0]+mul(mul(x,z),cl(X,Z,Y))[0]+mul(mul(y,z),cl(Y,Z,X))[0])
    if CD**2*top<=budget**2:return 1
    assert dep<69,([tuple(t/S for t in i) for i in [X,Y,Z]],k,top/S**2,budget/S)
    sides=[X,Y,Z];ax=max(range(3),key=lambda j:sides[j][1]-sides[j][0])
    a,b=sides[ax];m=(a+b)//2
    assert a<m<b
    sides[ax]=(a,m)
    g=solve(*sides,k,dep+1)
    sides[ax]=(m,b)
    return g+solve(*sides,k,dep+1)
def plateaus():
    # [(H-A(r)-20(r-.989)^2) r^8+(26/9) 36(r-1)^2] on [.97,1.02].
    for k,f in [(LOWER,range(970,1000)),(UPPER,range(1000,1020))]:
        h=[Q(HULL,10000)-6+k-20*Q(".989")**2,5-2*k+40*Q(".989"),k-20]
        c=[Q(104),Q(-208),Q(104)]+[Q(0)]*5+h
        for j in f:
            x=Q(j,1000)
            q=[sum(c[l]*comb(l,i)*x**(l-i) for l in range(i,11))/1000**i for i in range(11)]
            for i in range(11):
                assert sum(q[l]*Q(comb(i,l),comb(10,l)) for l in range(i+1))>0
    assert min(par(9700*U),par(10200*U))>8800*U+1
    assert 1+Q(25,4*LOWER)<Q("1.1")
    assert Q("1.83")**2/(2*Q(".97")**2)-1<Q(".80")
    assert Q("1.5")**2/(2*Q("1.02")**2)-1>0
    assert Q("1.96")**2/(2*Q("1.02")**2)-1>Q(".81")
    assert (2/Q("1.94"))**2*(Q("2.04")**2-Q("1.5")**2)<Q("1.5")**2-Q(".05")**2
    assert Q(25,2)*Q(".7713")*Q("1.1")<11
    assert 2*Q(".88")-Q(".7713")>Q(".98")
    print("plateaus: 550 Bernstein coefficients",flush=True)

def outside():
    Q=[8550*U,9300*U,S,11200*U]
    pairs=list(zip(Q,Q[1:]))
    n=sum(boxline(a,b,-1) for a,b in pairs)+sum(boxline(R[i],R[i+1],i) for i in range(len(R)-1))
    assert n==95
    print("1d intervals",n,flush=True)
    tot=0
    for k in range(len(R)-1):
        ans=sum(solve(x,y,(R[k],R[k+1]),k) for x in pairs for y in pairs if x[0]<=y[0])
        print('range',R[k]/S,R[k+1]/S,ans,flush=True)
        tot+=ans
    assert tot==(4788 if ANALYTIC else 793083)
    print('3d outside PASS',tot,flush=True)

if __name__=="__main__":
    assert par(R[0])==V[0] and V[-2]==V[-1]==0
    assert 2*CN*4450>=CD*HULL
    assert (CN,CD,LOWER,UPPER,HULL)==(26,9,107,28,10284)
    assert 0<36+60*Q("-0.145")<36+60*Q("-0.07")<32
    assert V[3]==V[4]==-7713*U and V[10]==V[11]==7713*U
    assert R[3:5]==[15000*U,18300*U] and R[10:12]==[19600*U,20000*U]
    assert Q(CN,CD)*Q(".445")+Q(".7713")>2*Q(HULL,10000)
    assert Q(CN,CD)*Q(".445")-Q(".7713")>=Q(HULL,20000)
    a=isqrt(5*S*S)
    assert (a+S)//4==80901699437494 and (a-S)//4==30901699437494
    central()
    plateaus()
    outside()
    print("ALL CHECKS PASS")
