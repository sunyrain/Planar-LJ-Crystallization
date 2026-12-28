"""Peaks shared by arbitrary strips on a periodic Lennard-Jones boundary.

Run python -I -B verify_peaks.py next to peaks.json.gz. Python 3.10+.
The optional --build FILE mode needs SciPy and writes a new witness list.
The search results are always checked by integer or rational arithmetic.
The geometric and analytic inputs are given in Peak-Recovery.tex.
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
LAM = F('.24')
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
            z=Path(__file__).with_name("peaks.json.gz")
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

    def linear(self,edges,path,angles,axis):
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
        return constant,c

    def project(self,edges,path,angles,axis):
        constant,c=self.linear(edges,path,angles,axis)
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
    angle=[F(0)]+[Dual(Fork(i,0),middle).angle(left(i)) for i in range(1,27)]
    err=[ceil(720*h/p0) for h in angle]
    shared=[]
    for i in range(17):
        dual=Dual(Fork(i,i),middle)
        edges=[left(j) for j in range(i,0,-1)]+[middle]+[right(j) for j in range(1,i+1)]
        path=[1]*i+[0]+[5]*i
        shared.append(dual.project(edges,path,angle[i:0:-1]+angle[:i+1],0))
    print("arm caps in quarter degrees",err)
    print("central horizontal projections",shared)
    table={}
    for m in range(27):
        for n in range(m+1):
            i=min(n,16)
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


def supports(a):
    if not a:return [(0,0)]
    if abs(a)==4:return [(0,2)]
    if abs(a) in (2,3):return [(1 if a>0 else -1,1)]
    return [(2*a,0),(a,1)]

def possible(x,n,s,t):
    return not any(far(x+u-v,n+i-j,1+int(bool(t))+(s==4)+(abs(t)==4))
                   for v,j in supports(s)
                   for u,i in supports(t))

def follow(z,h):
    for i in h:
        z=add(z,i)
        yield z

def short(z1,z2):
    x,n=z2[0]-z1[0],z2[1]-z1[1]
    if abs(x)>abs(n):
        m=(abs(x)+n-2)//2
        if x<0:
            return [2]*m+[3]+[4]*(m-n)
        return [1]*m+[0]+[5]*(m-n)
    if n>=0:
        return [2]*((n-x)//2)+[1]*((n+x)//2)
    return [5]*((-n+x)//2)+[4]*((-n-x)//2)

class Patch:
    """Minimal contacts of two marked sites and their core cones."""
    def __init__(self,s,T,t,pad=2):
        self.T,self.s,self.t=T,s,t
        if T==S0:raise ValueError()
        u=supports(s)[0]
        dx,dn=supports(t)[0]
        v=(T[0]+dx,T[1]+dn)
        z=([2,1] if s==4 else [steps.index(u)])+short(u,v)
        if abs(t)==4:z+=([4,5] if t==4 else [5,4])
        elif t:z+=[(steps.index((dx,dn))+3)%6]
        pts=[S0]+list(follow(S0,z))
        assert pts[-1]==T
        self.depth=max(max(i for x,i in pts)+pad,2,T[1]+2)
        self.cores=set()
        self.extras={}
        self.forbidden=set()
        self.attach(S0,s)
        self.attach(T,t)
        if self.cores & self.forbidden:raise ValueError()
        if self.linked(S0,T):raise ValueError()
        for i in range(len(z)):assert self.linked(pts[i],pts[i+1])
        i=0
        while i<len(z)-1:
            if (z[i]-z[i+1])%6 in (2,4) and self.linked(pts[i],pts[i+2]):
                k=steps.index((pts[i+2][0]-pts[i][0],pts[i+2][1]-pts[i][1]))
                z[i:i+2]=[k]; pts.pop(i+1);i=max(0,i-1)
            else:i+=1
        self.path=tuple(z)
        self.pts=pts
        self.edges=[edge(p,q) for p,q in zip(pts,pts[1:])]
        assert all(self.linked(p,q) for p,q in zip(pts,pts[1:]))
    def include(self,z):
        if z in self.cores or z[1]>self.depth:
            return
        self.cores.add(z)
        self.include(add(z,1))
        self.include(add(z,2))
    def attach(self,z,s):
        if not s:return self.include(z)
        x,n=z
        if abs(s)==1:
            self.include((x+2*s,n))
            self.forbidden.update([z,(x-s,n+1)])
            self.extras.setdefault(z,set()).update([(x+2*s,n),(x+s,n+1)])
        elif abs(s)==4:
            a=s//4
            r,w=(x-a,n+1),(x+a,n+1)
            self.attach(r,2*a)
            self.forbidden.update([z,w])
            self.extras.setdefault(z,set()).update([r,w])
            self.extras.setdefault(w,set()).update([r,(x,n+2)])
        elif abs(s)==3:
            a=s//3
            w=(x+2*a,n)
            self.attach(w,-2*a)
            self.forbidden.update([z,(x-a,n+1)])
            self.extras.setdefault(z,set()).update([w,(x+a,n+1)])
        else:
            a=s//2
            r=(x-a,n+1)
            self.attach(r,a)
            self.forbidden.update([z,(x+2*a,n)])
            self.extras.setdefault(z,set()).update([r,(x+a,n+1)])
    def linked(self,u,v):
        if (v[0]-u[0],v[1]-u[1]) not in steps:return False
        if u in self.cores and v in self.cores:return True
        return v in self.extras.get(u,()) or u in self.extras.get(v,())
    def nodes(self):return self.cores|set(self.extras)

def near(g):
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
    if (x,n)==(3,1) and g.s==1 and g.t==0:
        d=max(d,1673000)
    if g.s in (1,3):
        force=Dual(g,edge(C0,B0))
        p=-force.project(g.edges,g.path,[force.angle(e) for e in g.edges],180)
    else:p=0
    return d,p

def collect():
    D={}
    cnt=0
    assert 340000**2*min(46**2,3*27**2)>4*(R+4080000)**2
    for s in (1,2,3,4):
        for t in (0,1,-1,2,-2,3,-3,4,-4):
            for x in range(-50,51):
                for n in range(-31,32):
                    if (x+n)%2 or not possible(x,n,s,t):
                        continue
                    try:g=Patch(s,(x,n),t)
                    except ValueError:continue
                    cnt+=1
                    y=near(g)
                    if y is not None:
                        D[s,x,n,t]=y
            if log.build: print("built",s,t,cnt,len(D),flush=True)
    print("patches, surviving directed estimates",cnt,len(D))
    return D


def extend(p,z,k,sign):
    """Attach k required predecessors, each with two core neighbours."""
    for _ in range(k):
        v=add(z,2 if sign==1 else 1)
        p.attach(v,sign)
        p.extras[z].add(v)
        z=v
    return z


def openedge(g,z):
    path=(1,2,3,4,5)
    pts=[z]+list(follow(z,path))
    assert pts[-1]==(z[0]-2,z[1])
    edges=[edge(a,b) for a,b in zip(pts,pts[1:])]
    return path,edges

def seam_first():
    '''Width of the gap in the frame of its horizontal edge.'''
    for s,t in product((1,3),repeat=2):
        g=Patch(s,(-2,0),-t)
        p,e=openedge(g,S0)
        d=Dual(g,edge(B0,(-2,2)))
        h=[d.angle(a) for a in e]
        z=[d.project(e,p,h,a) for a in (180,90,270)]
        print("opening",s,t,z,flush=True)
        assert z[0]>0 and min(z[1:])>=-340000
    assert 117**2+34**2<122**2

def widened(s,op,i,T,t,join):
    g=Patch(s,T,t,pad=4)
    z=extend(g,S0,i,1)
    w=(z[0]-2,z[1])
    g.attach(w,-op)
    if join:g.extras[w].add(T)
    assert not g.cores & g.forbidden,(s,op,i,T,t)
    d=Dual(g,edge((z[0],z[1]+2),(z[0]-2,z[1]+2)))
    ang=lru_cache(None)(d.angle)
    p,e=openedge(g,z)
    b,a=d.linear(e,p,[ang(h) for h in e],0)
    u=[ang(h) for h in g.edges]
    best=1220000
    ax=(180 if not T[1] else (150 if T[1]>0 else 210))
    for axis in (ax-12,ax,ax+12):
        c,r=d.linear(g.edges,g.path,u,axis)
        for num in (8,12,16,20):
            v=d.minimum([10*x+num*y for x,y in zip(r,a)])/10
            best=max(best,((c+F(num,10)*(F('1.17')+b)+v)*S).__floor__())
    return best

def refine():
    seam_first()
    table={}
    for i in range(3):
        for s in ([1,3] if i==0 else [1,2]):
            for op in (1,3):
                cand=[(0,0,-op),(1,1,0),(2,0,0 if op==1 else 2)]
                if op==1:
                    cand+=[(1,-1,t) for t in (-1,-2)]
                    cand+=[(2,-2,t) for t in (-1,-2,4,-4)]
                else:cand+=[(1,-1,4)]
                for j,n,t in cand:
                    T=(-2-i-j,i+n)
                    key=(s,i,op,*T,t)
                    if (s,*T,t) not in D:continue
                    table[key]=widened(s,op,i,T,t,j==1 and n==-1)
                if log.build:print('refined',s,i,op,len(table),flush=True)
    return table


def core_credits(forks):
    """Refine the first column of Sections 609-610 and 626-628."""
    from math import factorial
    L, U, J, R = F("1.06091"), F("1.061"), F("1.155"), 60
    b, pi3, one = F(".866"), F("1.047198"), F(1)


    def directions(R):
        for j in range(R+1):
            for k in range(R+1):
                n = j*j+j*k+k*k
                if 1 < n <= R*R:
                    yield j, k, n


    def tail(R, p):
        return F(22, 7)/b*(1+F(1, R))**p/((p-2)*(R-1)**(p-2))


    def downroot(x):
        return F(isqrt(x.numerator*10**24//x.denominator), 10**12)


    def cosine(x):
        if x >= F("3.14159"):
            return -one
        return max(-one, sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(8)))


    scale = 10**10
    width, depth = 14, 20


    def turns():
        delta = F(".02")
        l, u, v = 1-delta, 1+delta, delta*F("2.4")
        assert (1-v*v/2+v**4/24)/2-b*(v-v**3/6) < 1-u*u/(2*l**2)
        assert (1-v*v/2)/2+b*(v-v**3/6) > 1-l*l/(2*u**2)

        @lru_cache(None)
        def lower(deg, half):
            c = cosine(deg*pi3/60+v*half/2)
            return (scale*c*(l if c >= 0 else u)).__floor__()

        def project(j, k, t):
            # Clock increments of 2 and 3 at straight joins and turns.
            path = [60]*(k+t)+[0]*(j-t)+[-60]*t
            a = [0]
            for x, y in zip(path, path[1:]):
                a.append(a[-1]+2+(x != y))
            points = list(zip(path, [abs(2*i-a[-1])+1 for i in a]))
            best = max(sum(lower(abs(deg-x), m) for x, m in points)
                       for deg in range(0, 61, 5))
            return F(best, scale)
        return project


    def blocked():
        delta, general = F(".02"), F(".34")
        project = turns()
        assert 4*L-2*U*U/27 > 4
        assert F(".008")+F("25.48")*F(".0202")*F(5, 3) < F(".866")
        def price(j, k, n, t):
            lower = general*downroot(F(n))
            if n < 625:
                lower = max(lower, project(j, k, t))
            if j and j+k-1<=17:
                lower=max(lower,F(forks[j+k-1,j-1],10**6))
            assert lower > F("1.59"), (j, k, t, lower)
            weight = F(2, 3) if n == 3 else F("1.066") if not j else F(5, 3)
            B = F(".008")+F("25.48")*(delta+delta**2/2)*weight
            if (j, k) == (2, 0):
                B = F(0)
            q = B/n**3+4*U*max(0, lower**(-6)-F(1, n**3))
            return (scale*q/(1 if k else 2)).__ceil__()

        W, K = width, depth
        V = [[[0]*(m+1) for k in range(K+1)] for m in range(W)]
        B = [[0]*(K+1) for m in range(W)]
        axial = rest = 0
        for j, k, n in directions(R):
            if j == 0:
                axial += price(0, k, n, 0)
                continue
            envelope = []
            q = 0
            for m in range(j):
                if n < 625 or not m:
                    q = max(q, price(j, k, n, m))
                envelope.append(q)
                if m >= W or k > K:
                    rest += q
                    continue
                for t, v in enumerate(envelope):
                    V[m][k][t] += v
                if j == m+1:
                    B[m][k] = (scale*F("3.134")/((1 if k else 2)*n**3)).__floor__()

        @lru_cache(None)
        def row(m, z, r):
            drop = m-r
            return sum(-B[m][k] if k < z-drop else V[m][k][min(m, max(0, z-k))]
                       for k in range(K+1))

        @lru_cache(None)
        def value(m, z, r):
            if m == W:
                return 0
            high = K+W
            return max(row(m, x, i)+value(m+1, x, i)
                       for x in range(max(1, z), high+1)
                       for i in [m if x > z else r])

        inside = value(0, 0, 0)
        remote = 4*U*general**(-6)*(J+F(2, R))*tail(R, 5)
        print("first record, axis, outside (1e-10), distant tail (1e-9)",
              inside, axial, rest, (remote*10**9).__ceil__())
        assert F(".996")-F(".127")-F(".348")-F(".016")-F(".037") == F(".468")
        assert remote<F(".020887") and value.cache_info().currsize==3480
        firsts=[]
        for d in range(1,35):
            first=row(0,d,0)+value(1,d,0)
            loss=F(first+axial+rest,scale)+remote
            credit=(F(".468")-loss)/2
            firsts.append((credit*10**6).__floor__())
            assert credit>F([54,199,234,247][min(d-1,3)],1000)
        print("core credits in millionths at first heights 1 through 34",firsts)

    blocked()



@lru_cache(None)
def charge(d,p,h,corrected):
    """Upper bound for h phi(r) + lambda V'(r) min(1,p/r), clipped at zero."""
    assert 1220000<=d<R
    t = F(d,S)
    assert 7*t**6>13*U
    assert 8*t**6>14*U
    if not corrected:
        return ceil(S*h*(2*U/t**6-LOW**2/t**12))
    if p>=0:
        return ceil(S*(h*(2*U/t**6-LOW**2/t**12)+
                       LAM*(12*U/t**7-12*LOW**2/t**13)*min(1,F(p,d))))
    high = F(0)
    for i in range(d,R,1000):
        t,v = F(i,S),F(i+1000,S)
        high = max(high,h*(2*U/t**6-LOW**2/t**12)+
                   LAM*F(p,S)*(12*LOW/v**8-12*U**2/v**14))
    return ceil(S*high)


def scalar_checks():
    # At most three contacts at the selected bottom site.
    assert cosq(229)>1-LO**2/(2*HI**2)
    assert cosq(251,True)<1-HI**2/(2*LO**2)
    assert 4*LO**2-HI**2>=F('1.673')**2
    assert 2*LO*cosq(17)>F('1.954')
    assert 13*LOW>7*HI**6
    assert 12*U/HI**7-12*LOW**2/HI**13<F('.643')
    assert cosq(196,True)<F('.657') and cosq(174,True)<F('.726')
    assert 60+6*F('2.75')<90
    t=F('.00021')
    assert LO*(1-t)>F('.855')
    assert U/LO**6<F('1.20')
    z=F('1.20')/(1-t)**6
    assert (156*z*z-84*z)/(1-t)**2<128
    assert 12*F('1.20')/(1-t)**8<F('14.58')
    assert 13*U<7*(F('1.22')-LO*t)**6
    disk=F(4,3)*(F('1.22')/LO-F(1,2))**-6
    assert disk<F('7.81') and 3*128+F('14.58')*disk<500
    move=LO*t*F('.11')-250*t*t
    print("large-force improvement in billionths",int(move*10**9))
    assert move>F('.0000116')
    w=F(R,S)/LO-F(1,2)
    tail=2*U/LO**6*2*w**-4*(1-1/(2*w*w))
    fees=[ceil(S*tail)]
    for extra in [0,1]:
        c=F('.643')*(1+F('.657')+extra*F('.726'))
        fees.append(ceil(S*(LAM*(c+F('.11'))+tail*(1+6*LAM/F('3.5')))))
    print("tail and correction charges, in millionths",fees)
    return fees

W=16
N=4

class Source:
    def __init__(self,s,i,seam):
        self.s=s
        self.i=i
        self.seam=seam
        self.corrected=(i==0 and not seam)

    @lru_cache(None)
    def price(self,x,n,t,inside=False):
        if abs(x)>W or abs(n)>N:return 0
        s,i=self.s,self.i
        if (s,x,n,t) not in D:return 0
        d,p=D[s,x,n,t]
        if t:
            f=1 if t>0 else -1
            if (abs(t),-f*x,-n,f*s) not in D:return 0
            d=max(d,D[abs(t),-f*x,-n,f*s][0])
        if self.seam and i<3:
            d=max(d,T.get((s,i,self.seam,x,n,t),0))
            if d>=R:return 0
        if s==1 and t==0:
            if (x,n)==(0,2) and i>0:d=max(d,1673000)
            if (x,n)==(3,-1) and inside:d=max(d,1673000)
        if t>0 and x==-n and abs(x)==2 and inside:
            d=max(d,1954000)
        return charge(d,p,F(1,2) if t else F(1),self.corrected)

    @lru_cache(None)
    def col(self,x,n):
        return sum(self.price(x,y,0) for y in range(n,N+1,2))
    @lru_cache(None)
    def grow(self,dx,x,n,prev,oprev,test):
        if x>W:return 0,()
        col=lambda x,n:self.col(dx*x,n)
        def options():
            a=col(x+1,n+1)
            b=col(x+1,n-1)
            for u,c,w,y,j in [('0',a+col(x+2,n),2,n,0),('1',a,1,n+1,1),('5',b,1,n-1,5)]:
                if j!=5 or (prev!=1 and oprev!=1):
                    yield u,c,w,y,j,j
            if prev!=1 and oprev!=1:
                yield 'o',b+self.price(dx*x,n-2,3*dx)+self.mate(dx,x+1,n-1,True)[0],0,0,-1,-1
            for k in range(2,W-x+5):
                a+=col(x+k,n+k)
                c=sum(self.price(dx*(x+j),n+j-2,-dx) for j in range(2,k+1))
                yield 'd'+str(k),a+c,k,n+k,1,1
                if oprev!=1:
                    yield 'D'+str(k),a+c+self.price(dx*(x+1),n-1,-2*dx),k,n+k,1,1
                if prev!=1 and oprev!=1:
                    b+=col(x+k,n-k)+self.price(dx*(x+k-2),n-k,dx)
                    yield 'a'+str(k),b,k,n-k,5,0
                    y=b+self.price(dx*(x+k-1),n-k-1,2*dx)
                    yield 'A'+str(k),y,k,n-k,5,1
                    yield 'aP'+str(k),y+self.mate(dx,x+k,n-k,False)[0],0,0,-1,-1
        best=(-1,())
        for u,c,w,y,pr,op in options():
            if test:
                if u[0].lower() not in test[0]:continue
                nexttest=test[1:]
            else:nexttest=()
            if pr<0:
                assert not nexttest
                v,wp=0,()
            else:v,wp=self.grow(dx,x+w,y,pr,op,nexttest)
            if c+v>best[0]:best=(c+v,(u,)+wp)
        assert best[0]>=0
        return best

    @lru_cache(None)
    def mate(self,dx,x,n,near1,far1=None,hat=True,contact=False):
        # Pay second half after meeting at a core peak, including far cap and optional hat.
        if x>W:return 0,0
        best=(-1,0)
        c=0
        for k in range(1,W-x+5):
            c+=self.col(dx*(x+k),n+k)
            if k>=2:c+=self.price(dx*(x+k),n+k-2,-dx)
            if k==1 and near1:continue
            if far1 is not None and (k==1)!=far1:continue
            pay=c
            if not contact:pay+=self.price(dx*(x+1),n-1,(-3 if k==1 else -2)*dx)
            if hat:
                pay+=max(self.price(dx*x,n-2,f*4*dx) for f in (1,-1)
                         if not (f==1 and near1 or f==-1 and k==1))
            pay+=self.grow(dx,x+k,n+k,1,1,())[0]
            best=max(best,(pay,k))
        assert best[0]>=0
        return best

    @lru_cache(None)
    def bottom(self,i,t,u,left):
        l,_=self.grow(-1,i,2+i,1,1,left)
        b=sum(self.col(x,2-x) for x in range(-i,t+1))
        if t>=3:b+=self.price(3,-1,0,True)-self.price(3,-1,0)
        b+=sum(self.price(x,-x,1,True) for x in range(-i,t-1) if abs(x)>=2)
        if u and t>=3:b+=self.price(t-1,1-t,2,True)
        return l+b

    def cost(self,i,t,u,left,right):
        b=self.bottom(i,t,u,left)
        if u==2:
            far1,hat=right
            r=self.mate(1,t,2-t,i+t==1,far1,hat,t==1)[0]
            two=i+t==1 and not hat
        else:
            r=self.grow(1,t,2-t,5,u,right)[0]
            two=t+u==2
        f=fees[1+int(not two)] if self.corrected else fees[0]
        return b+r+f

@lru_cache(None)
def source(s,i,seam):
    return Source(s,i,seam)

lefts=[('0','a'),('0','5','ao'),('0','5','015d'),('0','01d'),
       ('1','0','ao'),('1','0','015d'),('1','1d'),('d',),('0','o')]
rights=[('a5o',),('01d',)]

def bill(k,u,left,right):
    m=k-1+min(1,u)
    credit=54000 if k==1 else 253000+234000*(k>=3)+247000*max(0,k-3)
    if right==rights[0]:credit+=180000
    if left==lefts[4]:credit+=190000
    seam=1 if left==lefts[0] else 3 if left==lefts[8] else 0
    costs=[source(3 if k==1 else 2 if k-i==1 else 1,min(i,3),seam).cost(
                i,k-i,u,left,right) for i in range(m)]
    return S*(1+min(1,u))+382120*m+credit-sum(costs)

def hatcost(far1):
    a=source(4,4,0)
    return a.col(0,2)+fees[0]+sum(a.mate(dx,0,2,False,(far1 if dx==1 else False),False,True)[0] for dx in (1,-1))

def report():
    assert max(abs(x) for s,x,n,t in D)<=W
    assert max(abs(n) for s,x,n,t in D)<=N
    assert 234-54>=180 and 199>=190
    assert min(234+247-253,2*247-253,3*247-253-234)>=180
    print("window",W,N,flush=True)
    table=[]
    interior=source(1,3,0).cost(W+1,W+3,0,(),())
    slope=382120+247000-interior
    print("interior price, gain per extra step",interior,slope,flush=True)
    assert slope>0
    for i,left in enumerate(lefts):
        def find(u,near1,opts):
            best=[]
            for right in opts:
                if near1:best.append((bill(1,u,left,right),1));continue
                v=[bill(k,u,left,right) for k in range(2,2*W+9)]
                best.append((min(v),2+v.index(min(v))))
                for k in range(2*W+4,2*W+8):
                    assert v[k-1]-v[k-2]==slope
            return min(best)
        a,b=find(0,False,rights),find(1,False,rights[1:])
        c=[find(2,w,[(z,h)]) for w,z in [(0,0),(0,1),(1,0)] for h in [0,1]]
        print("case",i+1,a,b,*c,flush=True)
        transfer=426000*((i==1)-(i==4))
        table.append([b[0]+transfer for b in [a,b]+c])
    vals=[min(col) for col in zip(*table)]
    print("post-transfer minima",vals)
    assert min(vals[0:2])>31000
    hats=[hatcost(x) for x in (False,True)]
    print("summit costs",hats)
    joined=[2*vals[2]-S,2*vals[3]-S+1382120-hats[0],
            vals[4]+vals[6]-S,vals[5]+vals[7]-S+1382120-hats[1]]
    print("joined pairs",joined)
    assert min(joined)>2*31000
    print("PASS")


def verify_duals():
    global log,forks,D,T,fees
    check_angles()
    log=Ledger()
    forks=far_table()
    core_credits(forks)
    D=collect()
    T=refine()
    print("opening estimates",len(T))
    log.finish()
    fees=scalar_checks()

if __name__=='__main__':
    verify_duals()
    report()
