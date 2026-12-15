"""Proof of local exclusion by a one-centre force and energy bound.
Python 3.12. Integer comparisons with directed rounding of the cosine grid via Arb.
"""
from fractions import Fraction as F
from flint import arb, ctx, fmpq
from math import isqrt
from bisect import bisect_left
import sys, numpy as np

if not __debug__:
    raise SystemExit("Keep assertions enabled.")
ctx.prec=180
M=720
D=200
N=166
R=F(D+N,D)
S=10**7
A=F(106091,100000)/F(855,1000)**6
p=F(6,100)
W=2*(1+6*p/R)
c=F(3)
w=R-F(1,2)
t=F(1,4)/R**2
assert (F(9,2)-6*t+4*t*t-t**3)*(1-t)**2>c*(1+2*t+t*t/3)
assert 3*w*w>c
T=2/w**4*(1-c/6/w**2)
ceil=lambda x:-((-x)//1)
def toarb(x):return arb(fmpq(x.numerator,x.denominator))
def cos_lower(j):
    val=(2*arb.pi()*j/M).cos()
    z=int(round(float((val*S).mid())))-2
    assert toarb(F(z,S))<val<toarb(F(z+4,S))
    return z
half=[cos_lower(j) for j in range(M//2+1)]
assert all(x>y for x,y in zip(half,half[1:]))
grid=half+half[-2:0:-1]+half[:1]
ca=np.array([min(x,y) for x,y in zip(grid,grid[1:])],dtype=np.int64)
cb=np.array([max(x,y)+4 for x,y in zip(grid,grid[1:])],dtype=np.int64)
assert len(ca)==M
neg=[-x for x in half]
def gap(i,j):
    # The cosine bound attains its maximum at a corner.
    h=max(F(a*a+b*b-D*D,2*a*b) for a in (D+i,D+i+1) for b in (D+j,D+j+1))
    k=bisect_left(neg,-h*S)-1
    assert k>1 and F(half[k],S)>h
    return k
dist=np.array([[gap(i,j) for i in range(N)] for j in range(N)],dtype=np.int64)
first=dist[0]
assert dist.min()>1 and dist.max()<M//2

def credit(i):
    # Radius r in [1+i/D,1+(i+1)/D]. The angular interval [-phi,phi]
    # lies in every disk in this bin throughout the current shell.
    n=2*D
    total=0
    for j in range(int(n*w),int(n*w)+n):
        rad=F(j+1,n)
        h=min(F((n//2)**2-(x-y)**2,x*y) for x in (j,j+1) for y in (n+2*i,n+2*i+2))
        if h<=0:continue
        phi=F(isqrt(int(h*S*S)),S)
        assert phi**2<=h
        val=W*phi*(rad**2-F(j,n)**2)*(rad**-6-c/4*rad**-8)*4/F(22,7)
        total+=int(val*S)
    return total
ret=np.array([credit(i) for i in range(N)],dtype=np.int64)
def coeff(r):
    return 2*r**-6-A*r**-12,12*p*(r**-7-A*r**-13)
def endpoint(i):
    h,k=coeff(F(i+D,D))
    a=ceil(h*S)
    k0,k1=int(k*S//1),ceil(k*S)
    assert abs(a)<10*S and max(abs(k0),abs(k1))<10*S
    # Products < 2*10^15. All entries rounded upwards.
    return a-np.minimum.reduce([-k0*ca,-k1*ca,-k0*cb,-k1*cb])//S+1
def remainder(i):
    r=F(i+D,D)
    # Interpolation remainder for each fixed polar angle.
    C=84*r**-8+156*A*r**-14+12*p*(56*r**-9+182*A*r**-15)
    return ceil(C*S/(8*D**2))
end=np.stack([endpoint(i) for i in range(N+1)])
reward=np.maximum(end[:-1],end[1:])+np.array([remainder(i) for i in range(N)])[:,None]-ret[:,None]
assert np.max(np.abs(reward))<20*S and M*20*S<10**13
# row d of best stores the best score ending at each radial bin at an index <= d.
neg_inf=-10**14
best=np.full((M,N),neg_inf,dtype=np.int64)
prev=np.arange(N)[None,:]
for j in range(1,M):
    scores=best[np.maximum(j-dist,0),prev].max(axis=1)
    scores=np.maximum(scores,0)+reward[:,j]
    best[j]=np.maximum(best[j-1],np.where((j>=first)&(M-j>=first),scores,neg_inf))
score=max(int(best[-1].max()),0)
U=W*T+F(score-int(ret[0]),S)
req=lambda s:(1+12*p)*s-2-12*p
print("angle grid, radial count, score, initial credit",M,N,score,int(ret[0]))
print("combined upper, required at .855",float(U),float(req(A)+F(3382,1000)/A))
print("test thresholds including escape and single-site deletion")
for r in (80,81,82,83,84,85):
    x=F(106091,100000)/F(r,100)**6
    print(r,float(req(x)),float(req(x)+F(3382,1000)/x))
assert (1+12*p)*A**2>F(3382,1000)
assert U<req(A)+F(3382,1000)/A
assert U<F(318,100) and req(A)+F(3382,1000)/A>F(319,100)
assert req(F(106091,100000)/F(82,100)**6)>F(328,100)
print("PASS",U,flush=True)
