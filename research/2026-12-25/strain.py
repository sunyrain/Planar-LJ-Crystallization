"""Interval bounds for the first variation of the frozen surface coefficient.
Uses the lattice vectors and the scale enclosure in verify.py, not certificate.json.
"""
from fractions import Fraction as F
from math import isqrt
from verify import R, S, parameters, vectors, tail, ceildiv


def polar(k):
    n,a,j = k
    # j positive except for the positive horizontal ray.
    return F(-a,j) if j else F(-3*R)


def intervals(n,lo,hi):
    t = n**3
    def w(a):
        return a*(2*S*t-a)
    def d(a):
        return 12*a*abs(a-S*t)
    den = S*t*t
    assert (n==1 and S<lo) or (n>=3 and 2*hi<S*t)
    return (min(w(lo),w(hi))//den,ceildiv(max(w(lo),w(hi)),den),
            min(d(lo),d(hi))//den,ceildiv(max(d(lo),d(hi)),den))


def evaluate():
    lo,hi,_,count = parameters()
    data = sorted(vectors(R),key=polar)
    assert len(data)==count
    # At bit 0 take lower weight and lower derivative magnitude.
    # We accumulate positive and negative derivative contributions separately.
    cache = {n:intervals(n,lo,hi) for n,_,_ in data}
    sum6 = sum(2*(S//n**3) for n,_,_ in data)
    z6lo,z6hi = F(sum6,S),F(sum6+2*count,S)+tail(6,R)
    energy = F(lo,2*S)*z6lo,F(hi,2*S)*z6hi
    z5 = sum(F(2*S,n*n*isqrt(S*S*n)) for n,_,_ in vectors(5))+tail(5,5)
    assert z5<7 and F(hi,S)*z5<9
    B,plus,minus = [],[],[]
    for bit in [0,1]:
        # Prefixes for w, positive w', and negative magnitude of w'.
        px,py = [0,0,0],[0,0,0]
        b = pos = neg = 0
        prev = None
        for n,a,j in data:
            if prev is not None:
                assert prev[0]*j-prev[1]*a>=0
            prev = (a,j)
            w,d = cache[n][bit],cache[n][bit+2]
            coeff = [w,d if n==1 else 0,d if n>1 else 0]
            # Coordinates a,j mean (2i+j,j) so the determinant is doubled.
            x,y,z = [px[k]*j-py[k]*a for k in range(3)]
            assert min(x,y,z)>=0
            b += w*x
            pos += w*y + coeff[1]*x
            neg += w*z + coeff[2]*x
            for k,c in enumerate(coeff):
                px[k] += a*c
                py[k] += j*c
        B.append(F(b,2*S*S))
        plus.append(F(pos,2*S*S))
        minus.append(F(neg,2*S*S))
    rem = F(hi,S)*tail(5,R)/F('0.86')
    B[1] += 9*rem
    # abs(w') <= 12 alpha n^-3. Omitted terms touch at least one tail index.
    dminus = minus[0]-plus[1]-108*rem, minus[1]-plus[0]+108*rem
    assert dminus[0]>0
    def root(q):
        return isqrt(q.numerator*S*S//q.denominator)
    bot,top = F(root(B[0]),S),F(root(B[1])+1,S)
    derivative = dminus[0]/top,dminus[1]/bot
    strain = derivative[0]/(72*energy[1]), derivative[1]/(72*energy[0])
    saving = derivative[0]**2/(144*energy[1]), derivative[1]**2/(144*energy[0])
    return {'abs(e*)':energy,'b*area':B,'sigma':(2*bot,2*top),
            'minus sigma prime':derivative,'spacing coefficient':strain,
            'energy saving':saving}


def show(x,upper):
    den = 10**10
    a = x*den
    k = ceildiv(a.numerator,a.denominator) if upper else a.numerator//a.denominator
    return f"{k//den}.{k%den:010d}"


if __name__=='__main__':
    res = evaluate()
    limits = {'minus sigma prime':('3.201392','3.201412'),
              'spacing coefficient':('0.01314670','0.01314679'),
              'energy saving':('0.02104388','0.02104415')}
    for key,(lo,hi) in limits.items():
        assert F(lo)<res[key][0]<=res[key][1]<F(hi)
    for name,(left,right) in res.items():
        print(name,show(left,False),show(right,True))
