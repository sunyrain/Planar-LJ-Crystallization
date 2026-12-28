"""All-period removal of separated triangular ears, exact certificate.

Use python -I -B verify_ears.py next to ears.json.gz (standard library).
Optional regeneration to a fresh path: add --build FILE (needs SciPy).
See the note for the geometry, force comparison and use of the sums.
"""
import gzip, json, sys
from pathlib import Path
from math import isqrt
from collections import defaultdict, deque
if not __debug__:
    raise RuntimeError("run with assertions enabled")

from itertools import product
from fractions import Fraction as F
from math import comb
from functools import lru_cache
EPS = F(225,100000)

def check_angles(subdiv=1):
    """Tensor-product Bernstein certificate on the length box."""
    assert (F('.08225')**3)**2 < (9*F('.00004'))**2*3
    def unit(i,t):
        return F(49,50)+F(i+t,25*subdiv)
    # Convert values on the equally spaced grid of degree d into
    # Bernstein coefficients using rational elimination.
    def matrix(d):
        A=[]
        for j in range(d+1):
            t=F(j,d)
            A.append([comb(d,i)*t**i*(1-t)**(d-i) for i in range(d+1)]
                     +[int(i==j) for i in range(d+1)])
        for j in range(d+1):
            A[j]=[x/A[j][j] for x in A[j]]
            for k in range(d+1):
                if k!=j:A[k]=[u-A[k][j]*v for u,v in zip(A[k],A[j])]
        return [r[d+1:] for r in A]
    deg=(2,3,3)
    M=[matrix(i) for i in deg]
    grid=list(product(*(range(i+1) for i in deg)))
    least=F(1)
    for h in product(range(subdiv),repeat=3):
        for sign in (1,-1):
            v={}
            for z in grid:
                a,b,c=(unit(i,F(t,d)) for i,t,d in zip(h,z,deg))
                y=2*a-b-c+sign*EPS
                v[z]=sign*((y+y*y/6)*b*c-(a*a-b*b-c*c+b*c))-F('.00004')*b*c
            for j,r in enumerate(M):
                v={z:sum(w*v[z[:j]+(k,)+z[j+1:]] for k,w in enumerate(r[z[j]])) for z in grid}
            least=min(least,min(v.values()))
    print("angle slack",least)
    assert least>0

S = 10**6
K = 10**10
LO,HI = F('.98'),F('1.02')
LOW,U = F('1.060911'), F('1.060912')
LAM = F('.28')
R = 3500000
p0,p1 = F('3.14159265358979'),F('3.14159265358980')
root = F('1.73205080756887')
assert root**2<3<(root+F(1,10**14))**2

def ceil(x):
    return -((-x.numerator)//x.denominator)

def atan(q,n):
    return sum(F((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(n))

assert p0 < 16*atan(5,14)-4*atan(239,5)
assert p1 > 16*atan(5,15)-4*atan(239,4)

@lru_cache(None)
def cosq(k,up=False):
    """Cosine of k quarter degrees, lower by default."""
    k = abs((k+720)%1440-720)
    if k in (0,360,720):
        return 1-F(k,360)
    z = F(k,720)*(p0 if up else p1)
    term = val = F(1)
    for j in range(1,15 if up else 14):
        term *= -z*z/((2*j)*(2*j-1))
        val += term
    return val

@lru_cache(None)
def proj(k,e):
    c = cosq(min(720,abs((k+720)%1440-720)+e))
    return (S*min(LO*c,HI*c)).__floor__()

@lru_cache(None)
def coefficients(deg):
    """Approximate cos and -sin/sqrt(3) to within 1/K."""
    t=4*deg
    c=round(cosq(t)*K)
    d=round(-cosq(360-t)*K/root)
    assert abs(cosq(t,True)*K-c)<=1
    assert abs(cosq(t)*K-c)<=1
    for q in (root,root+F(1,10**14)):
        for up in (False,True):
            assert abs(-cosq(360-t,up)*K/q-d)<=1
    return c,d

def add(z,i):
    x,n=z
    u,v=steps[i%6]
    return x+u,n+v

def edge(p,q):
    return tuple(sorted((p,q)))

steps=[(2,0),(1,1),(-1,1),(-2,0),(-1,-1),(1,-1)]
S0,A0,B0,C0=(0,0),(2,0),(0,2),(1,1)

class Ledger:
    """A list of signed row multipliers. Numbers are checked, never trusted."""
    def __init__(self):
        self.used=0
        self.nnz=0
        self.build=len(sys.argv)==3 and sys.argv[1]=='--build'
        if self.build:
            self.data=[]
        else:
            assert len(sys.argv)==1
            z=Path(__file__).with_name("ears.json.gz")
            self.data=json.loads(gzip.decompress(z.read_bytes()))

    def take(self,patch,c):
        if self.build:
            self.data.append(solve(patch,c))
        v=self.data[self.used]
        self.used+=1
        self.nnz+=len(v)//2
        assert len(v)%2==0 and all(type(i) is int for i in v)
        return zip(v[::2],v[1::2])

    def finish(self):
        assert self.used==len(self.data)
        print("dual witnesses, nonzero multipliers",self.used,self.nnz)
        if self.build:
            raw=json.dumps(self.data,separators=(',',':')).encode('ascii')
            with Path(sys.argv[2]).open('xb') as f:
                f.write(gzip.compress(raw,mtime=0))

def solve(p,c):
    """Optional search, deliberately outside the arithmetic of verification."""
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    n,m=p.n,len(p.rows)
    if p.matrix is None:
        I=np.repeat(np.arange(m),5)
        J=np.array([[a,b,n+a,n+b,n+d] for a,b,d in p.rows]).ravel()
        A=np.tile([-1,1,1,1,-2],m)
        p.matrix=coo_matrix((np.r_[A,-A],(np.r_[I,I+m],np.tile(J,2))),
                            shape=(2*m,2*n)).tocsr()
    b=[(None,None)]*n+[(-.02,.02)]*n
    b[p.base]=(0,0)
    res=linprog(np.array(c)/K,A_ub=p.matrix,b_ub=np.full(2*m,float(EPS)),
                bounds=b,method='highs')
    assert res.success
    v=res.ineqlin.marginals
    out=[]
    for i,y in enumerate(v[:m]-v[m:]):
        z=int(round(y*K))
        if z: out.extend([i,z])
    return out

class Dual:
    def __init__(self,g,base):
        nodes=set(g.nodes())
        edges=sorted({edge(p,add(p,i)) for p in nodes for i in range(3)
                      if g.linked(p,add(p,i))})
        self.n=n=len(edges)
        self.id=d={u:i for i,u in enumerate(edges)}
        self.base=d[base]
        self.rows=[]
        self.matrix=None
        near=[[] for _ in edges]
        for p in sorted(nodes):
            for i in range(6):
                q,r=add(p,i),add(p,i+1)
                if not all(e in d for e in (edge(p,q),edge(p,r),edge(q,r))):
                    continue
                a,b,c=d[edge(p,q)],d[edge(p,r)],d[edge(q,r)]
                self.rows.append((a,b,c))
                near[a].append(b)
                near[b].append(a)
        todo=deque([self.base])
        hops={self.base:0}
        while todo:
            i=todo.popleft()
            for j in near[i]:
                if j not in hops:
                    hops[j]=hops[i]+1
                    todo.append(j)
        assert len(hops)==n
        self.hops=[hops[i] for i in range(n)]

    def minimum(self,c):
        """Every variable w is bounded by .083 times its graph distance."""
        v=c.copy()
        norm=0
        n=self.n
        for i,y in log.take(self,c):
            assert 0<=i<len(self.rows)
            a,b,d=self.rows[i]
            norm+=abs(y)
            v[a]+=y
            v[b]-=y
            v[n+a]-=y
            v[n+b]-=y
            v[n+d]+=2*y
        error=sum(abs(q)*h for q,h in zip(v[:n],self.hops))
        return -(EPS*norm+F(1,50)*sum(map(abs,v[n:]))+F(83,1000)*error)/K

    def angle(self,e):
        if self.id[e]==self.base:
            return F(0)
        c=[0]*(2*self.n)
        c[self.id[e]]=K
        return F(ceil(-self.minimum(c)*S/root),S)

    def project(self,edges,path,angles,axis):
        c=[0]*(2*self.n)
        constant=0
        assert len(edges)==len(path)==len(angles)
        for e,j,h in zip(edges,path,angles):
            i=self.id[e]
            u,v=coefficients((60*j-axis)%360)
            c[self.n+i]+=u
            c[i]+=v
            assert 0<=h<=2  # |w| <= 2 sqrt(3)
            constant+=F(u-6,K)-max(0,F(u+1,K))*h*h/2-h**3/6-h/50
        return ((constant+self.minimum(c))*S).__floor__()


class Fork:
    """Two translated downward cones with their top ends at heights -m,-n."""
    def __init__(self,m,n):
        self.pts={(x,j) for j in range(-m,3) for x in range(-2*m-j,j+1,2)}
        self.pts.update((x,j) for j in range(-n,3) for x in range(2-j,2+2*n+j+1,2))

    def nodes(self):
        return self.pts

    def linked(self,x,y):
        return x in self.pts and y in self.pts

def left(m):
    return edge((-m,-m),(1-m,1-m))

def right(m):
    return edge((2+m,-m),(1+m,1-m))

def far_table():
    middle=edge(S0,A0)
    angle=[F(0)]+[Dual(Fork(i,0),middle).angle(left(i)) for i in range(1,18)]
    err=[ceil(720*h/p0) for h in angle]
    shared=[]
    for i in range(9):
        dual=Dual(Fork(i,i),middle)
        edges=[left(j) for j in range(i,0,-1)]+[middle]+[right(j) for j in range(1,i+1)]
        path=[1]*i+[0]+[5]*i
        shared.append(dual.project(edges,path,angle[i:0:-1]+angle[:i+1],0))
    print("arm caps in quarter degrees",err)
    print("central horizontal projections",shared)
    table={}
    for m in range(18):
        for n in range(m+1):
            i=min(n,8)
            horiz=shared[i]+sum(proj(240,h) for h in err[i+1:m+1])+sum(
                    proj(240,h) for h in err[i+1:n+1])
            slope=max(proj(t,0)+sum(proj(240-t,h) for h in err[1:m+1])+
                      sum(proj(-240-t,h) for h in err[1:n+1])
                      for t in range(0,361,20))
            table[m,n]=max(horiz,slope)
    return table

def far(x,n,ears):
    """Tests on two core supports at relative displacement (x,n)."""
    limit=R+1020000*ears
    q4=x*x+3*n*n
    if 340000**2*q4>=4*limit**2:
        return True
    if abs(x)<=abs(n):
        return 750000**2*q4>=4*limit**2
    m=(abs(x)+abs(n)-2)//2
    return forks[m,m-abs(n)]>=limit

def possible(x,n,s):
    return not any(far(x+u-v,n+i-j,1+int(bool(s)))
                   for v,j in ((2,0),(1,1))
                   for u,i in (((2*s,0),(s,1)) if s else [(0,0)]))


class ContactPatch:
    def __init__(self,T,sign,pad=2):
        self.T,self.sign=T,sign
        x,n=T
        W=(x+2*sign,n)
        self.W=W
        m=max(n,0,(abs(W[0]-2)+n-2)//2)
        self.depth=m+pad
        self.cores=set()
        self.tips={}
        self.forbidden=set()
        self.tip(S0,1)
        if sign:
            if T==S0: raise ValueError()
            self.tip(T,sign)
        else:
            self.include(T)
        if self.cores & self.forbidden: raise ValueError()
        if not sign and T in (C0,A0): raise ValueError()
        self.path=self.route()
        pts=[S0]
        for h in self.path:
            nxt=add(pts[-1],h)
            assert self.linked(pts[-1],nxt),(T,sign,self.path,pts,nxt)
            pts.append(nxt)
        assert pts[-1]==T
        self.pts=pts
        self.edges=[edge(p,q) for p,q in zip(pts,pts[1:])]
    def include(self,z):
        if z in self.cores or z[1]>self.depth:
            return
        self.cores.add(z)
        self.include(add(z,1))
        self.include(add(z,2))
    def tip(self,z,s):
        x,n=z
        self.tips[z]=((x+2*s,n),(x+s,n+1))
        self.include((x+2*s,n))
        self.forbidden.update([z,(x-s,n+1)])
    def linked(self,u,v):
        if (v[0]-u[0],v[1]-u[1]) not in steps:return False
        if u in self.tips:return v in self.tips[u]
        if v in self.tips:return u in self.tips[v]
        return u in self.cores and v in self.cores
    def nodes(self): return self.cores|set(self.tips)
    def route(self):
        x,n=self.W
        d=x-2
        if abs(d)>abs(n):
            m=(abs(d)+n-2)//2
            if d<0:
                z=(2,)*m+(3,)+(4,)*(m-n)
            else:
                z=(1,)*m+(0,)+(5,)*(m-n)
        elif n>=0:
            z=(2,)*((n-d)//2)+(1,)*((n+d)//2)
        else:
            z=(5,)*((-n+d)//2)+(4,)*((-n-d)//2)
        z=[0]+list(z)+([3 if self.sign==1 else 0] if self.sign else [])
        pts=[S0]
        for h in z: pts.append(add(pts[-1],h))
        i=0
        while i<len(z)-1:
            if (z[i]-z[i+1])%6 in (2,4) and self.linked(pts[i],pts[i+2]):
                k=steps.index((pts[i+2][0]-pts[i][0],pts[i+2][1]-pts[i][1]))
                z[i:i+2]=[k]; pts.pop(i+1);i=max(0,i-1)
            else:i+=1
        return tuple(z)

def close_pair(g):
    # Only the projection must be valid. The chosen angle need not be optimal.
    x,n=g.T
    axis=max(range(360),key=lambda k:
             x*coefficients(k)[0]-3*n*coefficients(k)[1])
    dual=Dual(g,g.edges[len(g.edges)//2])
    h=[dual.angle(e) for e in g.edges]
    d=1220000
    for b in (0,10,-10,20,-20):
        d=max(d,dual.project(g.edges,g.path,h,axis+b))
        if d>=R:
            return None
    if (x,n)==(3,1):
        assert g.sign==0
        d=max(d,1673000)
    force=Dual(g,edge(C0,B0))
    p=-force.project(g.edges,g.path,[force.angle(e) for e in g.edges],156)
    if (x,n)==(-2,0):
        assert g.sign==-1
        p=min(p,-538000)
    return d,p

def collect():
    D={}
    counts=[0,0,0]
    assert 340000**2*min(34**2,3*20**2)>4*(R+2040000)**2
    for s in (0,1,-1):
        for x in range(-38,39):
            for n in range(-20,21):
                if (x+n)%2 or not possible(x,n,s):
                    continue
                try:
                    g=ContactPatch((x,n),s)
                except ValueError:
                    continue
                counts[s]+=1
                r=close_pair(g)
                if r is not None:
                    D[x,n,s]=r
        if log.build: print("built sign",s,counts,len(D),flush=True)
    print("local patches by sign 0, +1, -1",counts)
    print("surviving directed estimates",len(D))
    return D


def charge(d,p,h):
    """Upper bound for h phi(r) + lambda V'(r) min(1,p/r), clipped at zero."""
    assert 1220000<=d<R
    t = F(d,S)
    assert 7*t**6>13*U
    assert 8*t**6>14*U
    if p>=0:
        return ceil(S*(h*(2*U/t**6-LOW**2/t**12)+
                       LAM*(12*U/t**7-12*LOW**2/t**13)*min(1,F(p,d))))
    high = F(0)
    for i in range(d,R,1000):
        t,v = F(i,S),F(i+1000,S)
        high = max(high,h*(2*U/t**6-LOW**2/t**12)+
                   LAM*F(p,S)*(12*LOW/v**8-12*U**2/v**14))
    return ceil(S*high)

def weights(D):
    W={}
    for (x,n,s),(d,p) in sorted(D.items()):
        if s:
            y=D.get((-s*x,-n,s))
            if y is None:
                continue
            d=max(d,y[0])
            p=(p+y[1]+1)//2
        v=charge(d,p,F(1,2) if s else 1)
        W[x,n,s]=v
        print("point %3d %3d %2d  d %7d  p %8d  cost %6d"%(x,n,s,d,p,v))
    print("weighted directed estimates",len(W))
    return W

def price(W):
    """Maximize separately on the two unrolled halves of the boundary."""
    def one(dx,x0,n0,prev):
        @lru_cache(None)
        def col(x,n):
            return sum(W.get((x,y,0),0) for y in range(n,21))
        @lru_cache(None)
        def grow(x,n,prev):
            if x*dx>38:
                return 0,''
            def line(u):
                j=dx*len(u) if u!='0' else 2*dx
                v=u.count('1')-u.count('5')
                w=0
                if abs(j)==2:
                    w+=col(x+dx,n+v//2)
                w+=col(x+j,n+v)
                if u=='11':
                    w+=W.get((x+j,n,-dx),0)
                if u=='55':
                    w+=W.get((x,n-2,dx),0)
                g,path=grow(x+j,n+v,u[-1])
                return w+g,u+' '+path
            return max(line(u) for u in ('0','1','5','11','55')
                       if prev+u[0]!='15')
        return grow(x0,n0,prev)
    l=one(-1,0,2,'1')
    r=one(1,2,0,'5')
    base=sum(v for (x,n,s),v in W.items() if 0<=x<=2 and not s and n>=2-x)
    print("middle, left, right",base,l[0],r[0])
    print("left maximizing extension",l[1].strip())
    print("right maximizing extension",r[1].strip())
    return base+l[0]+r[0]

def scalar():
    assert cosq(229)>1-LO**2/(2*HI**2)
    assert cosq(251,True)<1-HI**2/(2*LO**2)
    assert 4*LO**2-HI**2>=F('1.673')**2
    for axis,lb in [(720,0),(360,-588000),(1080,-588000)]:
        assert sum(proj(240*k-axis,h) for k,h in zip((1,2,3,4,5),
                   (77,44,0,44,77))) >= lb
    assert cosq(140)>F(".8191") and cosq(220,True)<F(".5736")
    assert F(".8191")**2*(F("1.22")**2-F(".588")**2) > (
        F(".538")+F(".5736")*F(".588"))**2
    assert 13*LOW>7*HI**6
    assert 12*U/HI**7-12*LOW**2/HI**13<F('.643')
    assert 12*LOW/LO**7-12*U**2/LO**13>F('-2.899')
    assert cosq(4*73,True)<F('.293') and cosq(4*95)>F('-.08716')
    contacts=2+LAM*(F('.643')+max(F('.293')*F('.643'),F('.08716')*F('2.899')))
    w=F(R,S)/LO-F(1,2)
    tail=2*U/LO**6*(1+6*LAM/F('3.5'))*2*w**-4*(1-1/(2*w*w))
    return ceil(S*contacts),ceil(S*tail)

def finish(inner):
    contacts,tail=scalar()
    total=contacts+inner+tail
    print("contacts, inner, exterior, total",contacts,inner,tail,total)
    # A large force can be tested on any one ear orbit in the original surface.
    t=F(".00075")
    assert LO*(1-t)>F(".855")
    assert U/LO**6<F("1.2")
    z=F("1.2")/(1-t)**6
    assert (156*z*z-84*z)/(1-t)**2<128
    tang=12*F("1.2")/(1-t)**8
    assert tang<F("14.58")
    assert 13*U<7*(F("1.22")-LO*t)**6
    disk=F(4,3)*(F("1.22")/LO-F(1,2))**-6
    assert disk<F("7.81") and 2*128+tang*disk<380
    small=F("3.38212")+F(".066")-F(total,S)-LAM*F(".30")
    large=LO*t*F(".30")-190*t*t
    print("margins in billionths, small and large forces",int(small*10**9),int(large*10**9))
    assert (contacts,inner,tail,total)==(2250790,1024137,75446,3350373)
    direct=F("3.38212")-F(total,S)-LAM*F(".10")
    step=F(".00025")
    assert direct==F(".003747") and LO*step*F(".10")-190*step**2>F(".00001")
    print("deletion margin at force .10 in millionths",int(direct*S))
    assert min(small,large)>F(".000113")
    print("PASS")


if __name__=='__main__':
    check_angles()
    log=Ledger()
    forks=far_table()
    D=collect()
    log.finish()
    finish(price(weights(D)))
