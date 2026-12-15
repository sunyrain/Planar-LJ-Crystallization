"""Exact triangle circulation inequalities. Python 3.12, python-flint 0.9.0."""
from flint import fmpz_mpoly_ctx
from math import comb
from itertools import product
from fractions import Fraction as Q
if not __debug__:
    raise SystemExit("Keep assertions enabled")
ctx=fmpz_mpoly_ctx.get(('t','u','v'))
t,u,v=ctx.gens()


def poly():
    # 3*(33+22*(r-1))*(r-1)^2/r^8 suffices for each side in the central cube.
    r=[t+1,u+1,v+1]
    f=[1-5*(x-1)-32*(x-1)**2 for x in r]
    g=[(99+66*(r[i]-1))*(r[i]-1)**2*(r[(i+1)%3]*r[(i+2)%3])**8 for i in range(3)]
    p=0
    for i in range(3):
        j,k=(i+1)%3,(i+2)%3
        x,y,z=r[i],r[j],r[k]
        h=z**2-x**2-y**2
        p+=f[i]**2*(x*y*z)**16
        p+=f[i]*f[j]*z**16*((x*y)**11*h**5-5*(x*y)**13*h**3+5*(x*y)**15*h)
    return sum(g)**2-p
def ortho(arr,deg):
    # (1+x)^deg p(x/(1+x)) along the first index, then cycle axes.
    tab=[[comb(deg-i,k-i) for k in range(i,deg+1)] for i in range(deg+1)]
    res={}
    for (i,j,k),a in arr.items():
        for n,b in enumerate(tab[i],i):
            z=(j,k,n)
            res[z]=res.get(z,0)+a*b
    return res

def bisect(d,axis):
    # Substitution x -> x/2 and x -> (1+x)/2, clearing powers of 2.
    a={}
    b={}
    m=max(z[axis] for z in d)
    for z,c in d.items():
        i=z[axis]
        w=c<<(m-i)
        a[z]=w
        for n in range(i+1):
            key=z[:axis]+(n,)+z[axis+1:]
            b[key]=b.get(key,0)+w*comb(i,n)
    return a,b

def prove(d,depth=0):
    e=d
    for axis in range(3):
        e=ortho(e,max(q[0] for q in e))
    if min(e.values())>=0:
        return 1
    if depth>15:
        raise ArithmeticError("unproved triangle box")
    axis=(1,2,0)[depth%3]
    return sum(prove(p,depth+1) for p in bisect(d,axis))

def central():
    p=poly().to_dict()
    s=[(tuple(map(int,k)),int(c)) for k,c in p.items()]
    m=max(sum(k) for k,c in s)
    assert min(sum(k) for k,c in s)==4
    print("central terms, degree",len(s),m,flush=True)
    total=0
    for a,b,c in product((-1,1),repeat=3):
        if b>c:continue
        l=tuple((-29 if h==-1 else 24) for h in (a,b,c))
        d={(i+j+k-4,j,k):v0*l[0]**i*l[1]**j*l[2]**k*200**(m-i-j-k)
            for (i,j,k),v0 in s}
        n=prove(d)
        total+=n
        print("octant",a,b,c,n,flush=True)
    print("PASS",total,flush=True)
# All geometric interval endpoints represent integers divided by S.
from functools import lru_cache
from math import isqrt
S=10**14
U=S//10000
R=[x*U for x in [11200,13000,13100,15000,18300,18500,18700,19000,19200,19400,19600,20000,20200,20400,20700,21000,22400]]
V=[x*U for x in [-608,-5700,-5810,-7900,-7900,-3700,-800,3300,5500,7000,7900,7900,7000,5600,2900,0,0]]
assert R[2]==13100*U and len(R)==len(V)
def maximum(a):return max(abs(a[0]),abs(a[1]))
def mul(a,b):
    c=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]]
    return min(c)//S,-((-max(c))//S)
def W(x):
    if x>13100*U:return 4450*U
    return (32 if x<9300*U else 36)*(x-S)**2*S**7//x**8
def par(x):
    return S-5*(x-S)-32*(x-S)**2//S
def lin(k,x):
    return V[k]+(V[k+1]-V[k])*(x-R[k])//(R[k+1]-R[k])
@lru_cache(200000)
def ranges(a,b,k):
    if k<0:
        u,v=par(a),par(b)
        F=(min(u,v)-1, max(u,v, (S+25*S//128 if a<=59*S//64<=b else 0)))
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
        ok=maximum(f)-3*w<=10700*U 
    else:
        ok=3*w-maximum(f)>=5350*U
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
    x,w=ranges(*X,-1);y,u=ranges(*Y,-1);z,v=ranges(*Z,k)
    budget=3*(w+u+v)
    if maximum(x)+maximum(y)+maximum(z)<=budget:return 1
    top=maximum(x)**2+maximum(y)**2+maximum(z)**2
    top-=2*S*(mul(mul(x,y),cs(X,Y,Z))[0]+mul(mul(x,z),cl(X,Z,Y))[0]+mul(mul(y,z),cl(Y,Z,X))[0])
    if top<=budget**2:return 1
    assert dep<69,([tuple(t/S for t in i) for i in [X,Y,Z]],k,top/S**2,budget/S)
    sides=[X,Y,Z];ax=max(range(3),key=lambda j:sides[j][1]-sides[j][0])
    a,b=sides[ax];m=(a+b)//2
    assert a<m<b
    sides[ax]=(a,m)
    g=solve(*sides,k,dep+1)
    sides[ax]=(m,b)
    return g+solve(*sides,k,dep+1)
def outside():
    Q=[8550*U,9300*U,S,11200*U]
    pairs=list(zip(Q,Q[1:]))
    n=sum(boxline(a,b,-1) for a,b in pairs)+sum(boxline(R[i],R[i+1],i) for i in range(len(R)-1))
    print("1d intervals",n,flush=True)
    tot=0
    for k in range(len(R)-1):
        ans=sum(solve(x,y,(R[k],R[k+1]),k) for x in pairs for y in pairs if x[0]<=y[0])
        print('range',R[k]/S,R[k+1]/S,ans,flush=True)
        tot+=ans
    print('3d outside PASS',tot,flush=True)

if __name__=="__main__":
    assert 10700*U==2*5350*U
    assert 99+66*Q("-0.07") < 3*32
    assert 99+66*Q("0.12") < 3*36
    a=isqrt(5*S*S)
    assert (a+S)//4==80901699437494 and (a-S)//4==30901699437494
    central()
    outside()
    print("ALL CHECKS PASS")
