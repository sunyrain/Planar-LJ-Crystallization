"""Independent 384-bit check of Appendix A.5--A.6 on a supplied partition.

No import of shifted.py. The transforms use the Laurent coefficients and
joint solve from finite_check.py. Pairing conjugate frequencies halves the
work. All signs are tested on fresh outward-rounded intervals. The agreement
check on printed bounds is a separate regression test, not the sign test.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import comb
from flint import arb, acb, fmpq, ctx
from finite_check import rebuild

if not __debug__:
    raise SystemExit("Keep assertions enabled.")


def num(q):
    z = Q(q)
    return arb(fmpq(z.numerator, z.denominator))


def compare(key, fresh, reported, floor=0):
    """The floor is strict. No tolerance is used for positivity."""
    x = arb(reported)
    assert fresh.is_finite() and fresh > num(floor), ("sign", key, fresh)
    assert x.is_finite() and x > num(floor), ("reported", key, x)
    # Numerical consistency across input precisions is checked independently
    # of the proof of the sign and of the exact byte-identity test.
    assert abs(fresh-x) < num("1e-30") * fresh, ("replay", key, fresh, x)


@lru_cache(maxsize=1)
def formulas():
    assert ctx.prec == 384
    lat, _, _, sol, (cols, poly, moment), _ = rebuild()
    pi = arb.pi()
    b = arb(3).sqrt()/2
    scale = pi/b
    sig, tau = num("0.34"), num("0.54")
    grow = pi*sig
    a, c = scale**6/(1440*lat["Z12"]), scale**3/(12*lat["Z6"])
    unit = 12*lat["d"]
    shift = num("0.445")/unit
    gamma = num("0.0014365")
    assert 0 < a < c
    assert arb("0.990193636287355187") < lat["a"] < arb("0.990193636287355188")
    assert arb("-3.382123478611066302") < lat["e"] < arb("-3.382123478611066301")
    # At a positive frequency j, twice the real part supplies the orbit ±j.
    # The coefficient of the slow direct wave is gamma on both sides.
    def wave(j, slow, transformed):
        k = sig if slow else tau
        z = acb(k,-arb(j)/18)
        if transformed:
            t = 1/(b*z)
            return t, grow - scale*t
        return acb(1), acb(0,pi*j/18) if slow else grow - pi*z

    for k in (sig,tau):
        assert 1/(b*b)-2*k*sig > 0
        assert 1/(b*k) < 4 and pi*(1/(b*b*k)-sig) < 14
        assert pi*(k/(b*b*(k*k+arb(25)/36))-sig) > num("0.6")
    for col in [*cols,poly]:
        for j in range(16):
            assert col.get(j,acb(0)).overlaps(col.get(-j,acb(0)).conjugate())
    def fast_amplitude(side,j):
        return sum(sol[side][k]*col.get(j,acb(0)) for k,col in enumerate(cols))
    waves = [[],[]]
    for side in (0,1):
        sign = 2*side-1
        for j in range(16):
            mult = 2 if j else 1
            for tr in (False,True):
                row = int(tr) ^ side
                for slow,coef in [(False,sign*fast_amplitude(row,j)),
                                     (True,(-1 if tr else 1)*gamma*poly[j])]:
                    amp, rate = wave(j,slow,tr)
                    assert rate.real <= 0
                    waves[side].append((mult*coef*amp,rate,slow and not tr))

    # The error formula uses the maximum over the 20 adjustable columns.
    # A.4 gives these norm caps for the independently solved system as well.
    basis = [[wave(j,False,tr) for j in range(16)] for tr in (False,True)]
    col_sizes = [[(2 if j else 1)*abs(col.get(j,acb(0))) for j in range(16)]
                 for col in cols[2:]]
    @lru_cache(maxsize=10000)
    def error(q,j):
        u = num(q)
        col_sum = arb(0)
        for row in basis:
            envelope = [abs(A)*abs(z)**j*(z.real*u).exp() for A,z in row]
            col_sum += max(sum(t*m for t,m in zip(envelope,col,strict=True)).upper()
                           for col in col_sizes)
        tail = ((5*pi/6)**j + 4*14**j*(-3*u/5).exp()) * 123
        return (num("4.5e-6")*col_sum + num("5.9e-10")*tail).upper()

    def gauss(q, side, j, absolute):
        # Integrate powers of πσ-πu/b against the signed Laplace densities.
        hi,lo = ((5,2),(-6,-3))[side]
        w = (grow*num(q)).exp()
        if absolute:
            return w*scale**j*(a*moment(q,hi+j)+c*moment(q,lo+j))
        return w*sum(comb(j,k)*grow**(j-k)*(-scale)**k *
                     (a*moment(q,hi+k)-c*moment(q,lo+k)) for k in range(j+1))

    @lru_cache(maxsize=6000)
    def jets(q,side,j,add):
        t = num(q)
        V = [gauss(q,side,n,False) for n in range(j,j+3)]
        for amp,rate,_ in waves[side]:
            term = amp*(rate*t).exp()*rate**j
            for k in range(3):
                V[k] += term.real
                term *= rate
        if add:
            assert side==0
            V = [v+shift*grow**(j+n)*(grow*t).exp() for n,v in enumerate(V)]
        return V

    def envelope(q,side,j,omit=False):
        t = num(q)
        return (gauss(q,side,j,True) + sum(abs(amp)*abs(rate)**j*(rate.real*t).exp()
                for amp,rate,is_p in waves[side] if not (omit and is_p))).upper()

    @lru_cache(maxsize=6000)
    def taylor(l,r,side,j,add):
        assert l<r and side in (0,1) and j in (0,2)
        mid,rad = (l+r)/2, num((r-l)/2)
        v,g,h = jets(mid,side,j,add)
        B = envelope(l,side,j+3)
        if add:
            B += shift*grow**(j+3)*(grow*num(r)).exp()
        common = rad**2*(min(arb(0),h.lower())/2-rad*B/6)
        ans = (v-rad*abs(g)+common-error(l,j)).lower()
        if not j:
            active = (1,3,4,7,9,12,13)
            n = 1 if add else min(active if side else active[1:],key=lambda p:abs(mid-p))
            val,slope,_ = jets(Q(n),side,0,add)
            remainder = error(min(l,Q(n)),2)*num(max(abs(l-n),abs(r-n)))**2/2
            other = v-val-num(mid-n)*slope-rad*abs(g-slope)+common-remainder
            ans = max(ans,other.lower())
        assert ans > 0, ("Taylor sign",l,r,side,j,add,ans)
        if add:
            ans = (unit*(-grow*num(r)).exp()*ans).lower()
        return ans

    @lru_cache(maxsize=6000)
    def margin(l,r,kind):
        low = taylor(l,r,0,2 if kind=="jet" else 0,True)
        L,H = num(l).sqrt(),num(r).sqrt()
        if kind=="jet":
            return low*num(l)**4*(1+L)**2/2-36
        if kind=="outer":
            x = (num(r)/2).sqrt()
            assert x < 1
            return low-num("0.445")+(1-x)**2/x**8
        assert kind in ("left","right")
        return low*num(l)**4-36*max(abs(L-1).upper(),abs(H-1).upper())**2

    s = Q(1,1000)
    mid = num(s)/2
    origin = gauss(s,1,1,False)-error(Q(0),1)
    for amp,rate,_ in waves[1]:
        origin += (amp*rate*(rate*mid).exp()).real - mid*abs(amp)*abs(rate)**2

    # Evaluate the removable limits and interval endpoints of A.5. The
    # Laurent representation avoids the sine quotient at a double zero.
    residues = sorted({(i*i+i*j+j*j)%36 for i in range(36) for j in range(36)})
    def ratio(t,n):
        z = acb(0,pi/18)
        if t==n:
            return sum(v*(z*k)**2*(z*k*n).exp() for k,v in poly.items()).real/2
        val = sum(v*(z*k*num(t)).exp() for k,v in poly.items())
        assert val.imag.contains(0)
        return val.real/num((t-n)**2)
    def min_ratio(lo,hi,roots):
        edges = [lo]+[Q(i+j,2) for i,j in zip(roots,roots[1:])]+[hi]
        assert edges==sorted(edges) and len(edges)==len(roots)+1
        return min(ratio(t,n).lower() for i,n in enumerate(roots) for t in edges[i:i+2])
    near = min_ratio(Q(29,2),Q(23),[16,19,21])
    far = min_ratio(Q(0),Q(36),residues+[36])
    tails = [(s, [(envelope(s,i,2,True)+error(s,2))/2 for i in (0,1)])
             for s in (Q(29,2),Q(23))]
    return taylor,margin,origin,near,far,tails


def replay(data):
    """Check each endpoint and value after the structure checks in audit.py."""
    with ctx.workprec(384):
        taylor,margin,origin,near,far,tails = formulas()
        compare("Fourier origin",origin,data["fourier_origin"],"0.58")
        compare("near sine",near,data["near_sine"],3)
        compare("periodic sine",far,data["full_sine"],"0.054")
        for (s,bounds),row,factor,cap in zip(tails,data["tails"],(3,"0.054"),
                                             ("0.00115","0.0000058"),strict=True):
            assert Q(row["from_s"])==s
            for i,(value,stored) in enumerate(zip(bounds,row["half"],strict=True)):
                assert value < num(cap) < num("0.0014365")*num(factor)
                compare(("tail",s,i),value,stored)
        checked=0
        for p in data["profiles"]:
            vals=[]
            for cell in p["cover"]:
                key = (Q(cell["a"]),Q(cell["b"]),p["side"],p["order"],False)
                val = taylor(*key)
                compare(key,val,cell["lower"])
                vals.append(val)
                checked+=1
            compare(("lowest",p["side"],p["left"]),min(vals),p["lowest"])
        for p in data["margins"]:
            for l,r,v in p["cover"]:
                k = p["kind"]
                compare((k,l,r),margin(Q(l),Q(r),k),v,"0.15" if k=="jet" else 0)
                checked+=1
        assert checked==130+142+1163+3+577+114==2129
        return checked
