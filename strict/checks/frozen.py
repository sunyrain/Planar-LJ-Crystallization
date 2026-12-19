"""Exact sorted-vector computation for the frozen support function and area."""
from fractions import Fraction as F
from math import isqrt
from exact import ROOT3,C0,C1,ALPHA,U,bounds,machin

if not __debug__:
    raise SystemExit("Enable assertions.")

def root(x,places=22):
    assert x>0
    Q=10**places
    m=isqrt((x.numerator*Q**2)//x.denominator)
    return F(m,Q),F(m+1,Q)

def weight(n):
    # Q=U. Monotonic dependence on alpha changes at n=1.
    def num(a):
        return a*(2*U*n**3-a)
    den=U*n**6
    a,b=num(ALPHA),num(ALPHA+1)
    return min(a,b)//den,max(a,b)//den+1

def displacements(R):
    v=[]
    for j in range(2*R+1):
        for i in range(-2*R if j else 1,2*R+1):
            n=i*i+i*j+j*j
            if n<=R*R:
                a,b=weight(n)
                assert 0<a<=b
                v.append((i,j,a,b))
    # Ordered by the angle of the displacement in [0,pi).
    v.sort(key=lambda row: (1,F(-row[0],row[1])) if row[1] else (0,0))
    return v

def moments(v,k):
    """Support radius, inradius squared and area prefactor of one rational polygon."""
    sx=sum(row[0]*row[k] for row in v)
    sy=sum(row[1]*row[k] for row in v)
    x,y=sx,sy
    u,z=0,0
    maxnorm=x*x+x*y+y*y
    minratio=None
    pair=0
    for row in v:
        i,j=row[:2]
        w=row[k]
        det=u*j-i*z
        assert det>=0
        pair+=w*det
        d=i*y-x*j
        assert d>0
        ratio=F(d*d,4*(i*i+i*j+j*j)*U**2)
        if minratio is None or ratio<minratio:
            minratio=ratio
        u+=w*i
        z+=w*j
        x-=2*w*i
        y-=2*w*j
        maxnorm=max(maxnorm,x*x+x*y+y*y)
    assert (x,y)==(-sx,-sy)
    return F(maxnorm,3*U**2),minratio,F(2*pair,U**2)

def certified(R=256):
    v=displacements(R)
    X,Y,Z=moments(v,2)
    x,y,z=moments(v,3)
    b0,b1=(a/2 for a in ROOT3)
    pi0,pi1=machin()
    t=F(8,3)*2*C1/(R-F(1,2))**3/(4*b0)
    M1=root(x)[1]
    M=(root(X)[0],M1+t)
    m=(root(Y)[0],root(y)[1]+t)
    A=(Z/(2*b1),z/(2*b0)+pi1*t*(2*M1+t))
    sigma=(2*root(b0*A[0])[0],2*root(b1*A[1])[1])
    # The polygon is a sum of segments, each of length 2*w*|p|/sqrt(3).
    lp=hp=0
    for i,j,a,b in v:
        r=isqrt(U*U*(i*i+i*j+j*j))
        lp+=a*r
        hp+=b*(r+1)
    per=(F(4*lp,U**2)/ROOT3[1],F(4*hp,U**2)/ROOT3[0]+2*pi1*t)
    perK=(per[0]*root(b0/A[1])[0],per[1]*root(b1/A[0])[1])
    delta=F(13,10000)
    Mf=M[1]-delta
    slack=sigma[1]-delta*perK[0]
    c6=root(F(1,4)+(pi1/3-b0)**2)[1]/(2*pi0)
    print(len(v),'opposite pairs at radius <=',R)
    for n,(lo,hi) in zip(('M_fr','m_fr','A_fr','sigma_fr','Per_fr','Per_K'),(M,m,A,sigma,per,perK)):
        assert lo<hi
        print(n,*bounds(lo,hi,10))
    for n,l in [('M upper',Mf),('sigma upper',slack),('sigma lower',2*F('0.44356')*root(pi0*b0)[0]),
                ('sigma_fr - sigma lower',perK[0]*delta),
                ('gap lower',F(1,6)-Mf*c6),('pi/6 gap',F(1,3)-Mf*(1-b0)),
                ('strong gap',F(9,52)-Mf*c6),('strong pi/6 gap',F(9,26)-Mf*(1-b0))]:
        print(n,*bounds(l,l,10))
    promised = [('1.43565422','1.43565433'),('1.29019932','1.29019943'),
                ('5.73287373','5.73287462'),('4.45637264','4.45637300'),
                ('8.74644761','8.74644824'),('3.39946671','3.39946722')]
    for (l,h),(u,v) in zip(promised,(M,m,A,sigma,per,perK)):
        assert F(l)<u<v<F(h)
    assert Mf<F('1.43435433') and slack<F('4.45195369')
    assert 2*F('0.44356')*root(pi0*b0)[0]>F('1.46326377')
    assert perK[0]*delta>F('0.00441930')
    assert F(1,6)-Mf*c6>F('0.04526232')
    assert F(1,3)-Mf*(1-b0)>F('0.14116629')
    assert F(9,52)-F('1.43435433')*c6>F('0.05167258')>F(31,600)>F(13,288)
    assert F(9,26)-F('1.43435433')*(1-b0)>F('0.15398680')
    M1=F('1.43435433')
    assert (F(9,52)-M1*c6)/(2*M1)>F('0.018')
    assert (F(9,26)-M1*(1-b0))/(M1*(1+b1))>F('0.05753')
    # Projection and experiment bounds, Appendix O.
    r2=root(F(2))[0]
    assert 3*(r2-1)*F('0.05167258')>F('0.06421045')
    assert 3*F('0.15398680')/(1+b1)>F('0.24756383')
    assert F('0.24756383')*(r2-1)>F('0.10254429')
    assert F('0.44356')*(1/pi1+F(1,12))>F(9,52)
    assert F(189,49)**2<15 and 6/F('0.88')<7 and 4*28<121
    return M,m,A,sigma

if __name__=='__main__':
    certified()
