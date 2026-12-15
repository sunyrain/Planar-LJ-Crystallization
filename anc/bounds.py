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
l3,u3,l7,l5=[F(i,1000) for i in (1732,1733,2645,2236)]
assert l3**2<3<u3**2 and l7**2<7 and l5**2<5
q=F(2122,1000)
few=(1+q*(F(1,9)/l3+F(1,32)))/b+q*8/(18*b*(l7-F(1,2))**3)
assert few < F(3,2)
p=F(22,7)
ratio=2*u3/F(314,100)
assert F(1,4)+F(3,4)*(ratio-1)**2<F(51,100)**2
assert (1-b)**2+(p/36)**2<F(16,100)**2
assert max(F(16,100),F(51,100)*p/10) < (1+l5)/20
assert F(1,6)-M/10==F(1,50) and F(1,6)-F(3,20)==F(1,60)
print("shells x 1e6:", rows, "sum",sum(rows))
print("short upper",float(few),"full upper",float(F(sum(rows),10**6)+tail))
print("PASS: sixfold bound M/10, net gap at least 1/50")

# Proposition G.3. Here M is the rational upper bound, not the true radius.
tau=M/10
margin=F(1,6)-tau
assert M >= margin > 0
assert margin/(2*M)==F(3,440)
# For 0 < r <= 2, 2*M/r - tau >= M - tau >= margin.
# Compare both coefficients after clearing the denominator in
# margin*r/(2*M-tau*r) = 3*r/(440-22*r).
assert M - tau >= margin
assert 440*margin == 3*2*M and 22*margin == 3*tau
assert margin/(M-tau)==F(1,66)
print("PASS G.3: 3/440 for cuts, 3r/(440-22r) for finite support, 1/66 at r=2")
