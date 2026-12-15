"""Rational checks for Sections 5.4, 6.1 and G.3. Standard Python only."""
from fractions import Fraction as F
from collections import Counter
from math import isqrt
if not __debug__:
    raise SystemExit("Keep assertions enabled.")
counts=Counter(i*i+i*j+j*j for i in range(-6,7) for j in range(-6,7)
               if 0 < i*i+i*j+j*j < 25)
assert 3*6**2>4*25
assert sorted(counts)==[1,3,4,7,9,12,13,16,19,21]
b=F(866,1000)
assert 4*b*b<3
rows=[]
for n,m in sorted(counts.items()):
    assert m==(12 if n in (7,13,19,21) else 6)
    r=F(1+isqrt(n*10**8-1),10000)
    assert r*r>=n
    a=F(1061,1000*n**3)
    val=F(1) if n==1 else 1-(1-a)**2
    cost=m*r*val/(6*b)
    rows.append(-((-cost*10**6)//1))
assert sum(rows)==1453487
tail=F(2122,1000)*8/(18*b*F(9,2)**3)
M=F(22,15)
assert tail==F(33952,2840913) and F(sum(rows),10**6)+tail<M
l3,u3=F(1732,1000),F(1733,1000)
assert l3**2<3<u3**2
lo,hi=F(314,100),F(22,7) # use 3.14 < pi < 22/7
e=hi/3-b
assert 0<lo/3-u3/2<e and 2*u3/3-lo/3<lo/3-u3/2
a=F(1,4)+e*e
assert a<F(2,7) and a<(2*lo*F(17,200))**2
assert hi/(6*l3)<1/hi # < 4*c6
# Endpoints and monotone polynomial estimates for 0 <= x <= 1/2.
assert F(1,24)-F(1,8)*F(1,4)-F(1,36)*F(1,8)>0
x=F(1,2)
assert -759+144*x+528*x*x<0
assert 360-759*x+72*x*x+176*x**3==F(41,2)
y=F(1,4)
assert (hi**2-2)*y<2 and 1-5*hi/16>0
assert F(1,8)+(F(5,4)-hi/2)*y-y*y/2>0
print("shells x 1e6:",rows,"sum",sum(rows))
print("full upper",float(F(sum(rows),10**6)+tail))
tau=F(1,8)
margin=F(1,6)-tau
assert F(17,200)*M==F(187,1500)<tau and margin==F(1,24)
print("PASS: c6 < 17/200, c6 M < 1/8, net gap at least 1/24")
# G.3 uses the rounded saving tau, with the radius bound M.
assert M-tau>=margin>0 and margin/(2*M)==F(5,352)
assert 352*margin==5*2*M and 15*margin==5*tau
assert margin/(M-tau)==F(5,161)
print("PASS G.3: 5/352 for cuts, 5r/(352-15r) for finite support, 5/161 at r=2")
