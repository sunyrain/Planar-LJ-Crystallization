import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix,vstack,hstack,eye
import math
A=1.06091/.855**6
Q = 10**5
def gridparts(*parts):
 a=[]
 for s,e,h in parts:
  n=int(math.ceil(round((e-s)/h,9)))
  a.extend(np.linspace(s,e,n+1)[:-1])
 a.append(e)
 return np.array(a)
def base_r(f=1):
 return gridparts((1,1.32,.004*f),(1.32,1.7,.005*f),(1.7,2.1,.01*f),(2.1,3,.02*f),(3,4,.05*f),(4,6,.1*f),(6,11,.2*f))
def base_t(f=1):
 return gridparts((.72,1.47,.03*f),(1.47,2.13,.06*f),(2.13,3,.11*f),(3,5,.22*f),(5,7,.4*f),(7,11,.6*f))
def factors(t,l,h):
 C=lambda r:(r[:,None]**2+t[None,:]**2-.25)/(2*r[:,None]*t[None,:])
 v=np.maximum(C(l),C(h))
 x=(np.sqrt(np.maximum((1-v)/(1+v),0))*Q-1e-7).clip(0).astype(int)/Q
 cos=(1-x*x)/(1+x*x)
 sin=2*x/(1+x*x)
 phi=2*x*(1-x**2/3)
 return [phi,sin,cos*sin,sin*(4*cos**2-1)/3]
def bern(x,y,j):
 b=(x*(3-j)+y*j)/3
 c=[x*x,(x*x+2*x*y)/3,(y*y+2*x*y)/3,y*y][j]
 d=x**(3-j)*y**j
 return 1,b,2*c-1,4*d-3*b
def rhs(l,h,c):
 d=l
 return np.maximum(*[(r**6*(2*r+.72*c)-A*(r+.72*c))/(d**12*(13*r-12*d)) for r in (l,h)])
def lp(t,r,D=4,J=10,com=0.0,show=False):
 N=len(t)
 l,h=r[:-1],r[1:]
 fixed=hstack([csr_matrix(a) for a in factors(t,np.ones(1),np.ones(1))]).toarray()[0]
 cost=np.r_[np.full(N,3.141593),np.zeros(3*N)]-fixed
 m1=[csr_matrix(a) for a in factors(t,l,h)]
 mats=[]; bs=[]
 dx=(np.minimum(1,h/2)+1)/D
 for k in range(D):
  x,y=-1+dx*k,-1+dx*(k+1)
  for j in range(4):
   if j==0 and k:continue
   b=bern(x,y,j)
   mats.append(hstack([m1[0]]+[m1[z].multiply(b[z][:,None]) for z in range(1,4)]))
   bs.append(rhs(l,h,b[1])+com)
 for k in range(J):
  for j in range(4):
   if j==0 and k:continue
   b=bern(-1+2*k/J,-1+2*(k+1)/J,j)
   mats.append(hstack([eye(N)*b[i] for i in range(4)]))
   bs.append(np.zeros(N))
 opt=linprog(cost,-vstack(mats),-np.hstack(bs),bounds=(None,None),method='highs-ipm',options={'primal_feasibility_tolerance':1e-10,'dual_feasibility_tolerance':1e-9})
 if not opt.success:
  print(opt.message,flush=True)
  return
 Z=np.array(np.split(opt.x,4))
 print('r',len(r),'t',len(t),'d',D,'j',J,'cost',round(opt.fun,7),'mass',round(sum(Z[0])*np.pi,5),'act',sum(Z[0]>1e-9),flush=True)
 if show:print(np.round(np.c_[t,Z.T][Z[0]>1e-9],6))
 return Z
