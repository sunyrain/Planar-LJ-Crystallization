# SPDX-License-Identifier: CC-BY-4.0
"""384-bit independent Laurent and joint-matrix check for the pure r^-12 kernel.
Adapted from calculations/finite_check.py and leaf_check.py, Qiu--Li--Li--Chen,
aa2f075. Recomputes all proof quantities. No import from the generator.
"""
from collections import Counter
from functools import lru_cache
from math import factorial
from flint import arb, acb, arb_mat, ctx, fmpq

if not __debug__:
    raise SystemExit("Assertions must be enabled")

LIMITS = dict(B="376", D="2.5e-8", C="7e-15", Cp="1.27e-7", repeat="2.45e-10",
              target="1.1e-28", contraction="1.9e-6", tail="5.9e-10", finite="4.5e-6")
SIZES = dict(plus="16.16", minus="3.89", norm="1")


def mul(left, right):
    result = {}
    for i, a in left.items():
        for j, b in right.items():
            result[i+j] = result.get(i+j, acb(0)) + a*b
    return result


def maximum(xs):
    return max(x.upper() for x in xs)


def errors(base, sizes):
    gain = (sizes['plus'] + sizes['minus']) * base['B']
    mix = base['C'] + base['repeat']
    contraction = base['D'] + gain*mix
    assert 0 < contraction < 1
    rhs = sizes['norm']*mix + arb(fmpq(2, 1000))*base['Cp'] + base['target']
    tail = rhs/(1-contraction)
    return dict(contraction=contraction, tail=tail, finite=gain*tail)


@lru_cache(maxsize=1)
def rebuild():
    """All calls are made inside the workprec(384) scope below."""
    assert ctx.prec == 384
    pi, b = arb.pi(), arb(3).sqrt()/2
    scale, h = pi/b, pi/18
    assert scale > arb("3.6")
    tau, sig = arb(27)/50, arb(17)/50
    free, gamma = arb(234)/1000, arb(2)/1000
    residues = sorted({(i*i+i*j+j*j) % 36 for i in range(36) for j in range(36)})
    F = [n for n in residues if 0 < n < 25]
    first_tail = [n for n in range(25,61) if n % 36 in residues]
    assert len(F)==10 and len(first_tail)==len(residues)==15

    @lru_cache(None)
    def moment(n, k):
        u = arb(fmpq(n.numerator, n.denominator))*scale
        if k == -1:
            return -(-u).ei()
        if k == 0:
            return (-u).exp()/u
        if k > 0:
            return ((-u).exp()+k*moment(n, k-1))/u
        return (u*moment(n, k+1)-(-u).exp())/(k+1)

    # The A.1 remainder argument also applies starting at 65.
    shells = Counter(i*i+i*j+j*j for i in range(-10,11) for j in range(-10,11)
                     if 0 < i*i+i*j+j*j <= 64)
    assert 3*11**2 > 4*64
    tail = 6*arb(-234).exp()/(1-arb("-3.6").exp())
    def lattice(q):
        total = arb(1)/(q*(q-1)) + arb(0,tail.abs_upper())
        for n, count in shells.items():
            total += count*(moment(n,q-1)+moment(n,-q))
        return total*scale**q/factorial(q-1)
    z6, z12 = lattice(3), lattice(6)
    alpha, d = z6/z12, z6**2/z12
    lattice_values = dict(Z6=z6, Z12=z12, alpha=alpha, d=d, e=-d/2, a=(-alpha.log()/6).exp())
    assert arb("1.06091") < alpha < arb("1.061") and z6 < arb("6.4") and d < arb("6.765")
    a, c = scale**6/(1440*z12), arb(0)
    # Variable exp(i*pi*s/18). The squared-sine factor at r is
    # 2-u*z-conj(u)/z. Cancel it before forming the C_r and L_r columns.
    imag = acb(0,1)
    phase = {r:(-imag*h*r).exp() for r in residues}
    def product(omit=None):
        v = {0:acb(1)}
        for r,u in phase.items():
            if r != omit:
                v = mul(v, {0:2,1:-u,-1:-u.conjugate()})
        return v
    P = product()
    cols = []
    for r in [0]+F:
        reduced = product(r)
        u = phase[r]
        cols.append(mul(reduced,{0:h*h}))
        cols.append(mul(reduced,{1:-imag*h*u/2,-1:imag*h*u.conjugate()/2}))
    assert len(cols)==22 and set(P)==set(range(-15,16))

    @lru_cache(None)
    def node(n):
        def diff(j):
            return sum(v*(imag*h*k)**j*(imag*h*k*n).exp() for k,v in P.items()).real
        Q = diff(2)/2
        assert Q>0 and diff(0).contains(0) and diff(1).contains(0)
        return Q, diff(3)/(6*Q)

    def coords(n, value, slope):
        Q, logder = node(n)
        return value/Q, (slope-logder*value)/Q

    def image(col, damping):
        out = []
        terms = []
        for k,v in col.items():
            w = acb(damping,-arb(k)/18)
            terms.append((v/(b*w), pi*(tau-1/(b*b*w))))
        for n in F:
            y = [(v*(n*w).exp(),w) for v,w in terms]
            vals = [sum(t*w**j for t,w in y) for j in (0,1)]
            assert all(v.imag.contains(0) for v in vals)
            out.extend(coords(n, vals[0].real, vals[1].real))
        return out

    def rhs_jets(l, k):
        out = []
        for n in F:
            val = a*moment(n,l)-c*moment(n,k)
            slope = -scale*(a*moment(n,l+1)-c*moment(n,k+1))
            factor = (pi*tau*n).exp()
            out.extend(coords(n, factor*val, factor*(slope+pi*tau*val)))
        return out

    mat = arb_mat([image(col,tau) for col in cols[2:]]).transpose()
    fixed, slow = image(cols[0],tau), image(P,sig)
    rhs = []
    for sign, tgt in [(1,rhs_jets(5,2)),(-1,rhs_jets(-6,-3))]:
        rhs.append([sign*(v-gamma*y)-free*x for x,y,v in zip(fixed,slow,tgt,strict=True)])
    ident = arb_mat([[int(i==j) for j in range(20)] for i in range(20)])
    def norm(m):
        return maximum(sum(abs(m[i,j]) for i in range(20)) for j in range(20))
    inv = [ (ident+mat).inv(), (ident-mat).inv() ]
    # Solve the original 40 equations together; do not use the generator's
    # symmetric/antisymmetric split to compute the reference coefficients.
    joint = arb_mat([[(ident if i//20==j//20 else mat)[i%20,j%20]
                      for j in range(40)] for i in range(40)])
    x = joint.solve(arb_mat([[v] for row in rhs for v in row]))
    solution = [[free,arb(0)]+[x[20*i+j,0] for j in range(20)]+[(2*i-1)*gamma]
                for i in range(2)]
    sizes = dict(plus=norm(inv[0]),minus=norm(inv[1]),
                 norm=maximum(sum(abs(v) for v in row[:-1]) for row in solution))

    # Appendix A.3 variation bounds and A.4 transformed column estimates.
    masses = {k:abs(P[k])+abs(P[-k]) for k in range(1,16)}
    weights = [[h**2*sum((arb(k-j)+arb(1)/2)*masses[k] for k in range(j,16)),
                h*sum(masses[k] for k in range(j,16))] for j in range(1,16)]
    assert all(sum(w[i] for w in weights)<123 for i in range(2))

    @lru_cache(None)
    def cost(slow_mode, finite, low, high):
        k = sig if slow_mode else tau
        v = tau if finite else sig
        def X(j):
            return 1/(b*b*(k*k+(arb(j)/18)**2))
        rate = pi*(k*X(high)-v)
        assert rate > 0
        slope = pi*(v*v+(arb(4)/3-2*k*v)*X(low)).sqrt()
        total = sum((1+abs(node(n)[1])+slope)*(-n*rate).exp()/node(n)[0]
                    for n in (F if finite else first_tail))*X(low).sqrt()
        return total if finite else total/(1-(-36*rate).exp())
    def rational(finite):
        return maximum(sum(w[i]*cost(True,finite,j-1,j) for j,w in enumerate(weights,1))
                       for i in range(2))
    def discrete(col,slow_mode):
        return sum(abs(v)*cost(slow_mode,False,abs(k),abs(k)) for k,v in col.items())
    unit = maximum((1+abs(node(n)[1]))/node(n)[0] for n in residues)
    raw = maximum(sum(scale**j*(a*moment(25,l+j)+c*moment(25,k+j)) for j in (0,1))
                  for l,k in [(5,2),(-6,-3)])
    target = unit*raw*(25*pi*sig).exp()/(1-(pi*sig-scale).exp())
    diff = pi*(tau-sig)
    ops = dict(B=rational(True),D=rational(False),
               C=maximum(discrete(col,False) for col in cols),Cp=discrete(P,True),
               repeat=(1+diff)/((36*diff).exp()-1),target=target)
    ops.update(errors(ops,sizes))
    for block,caps in ((ops,LIMITS),(sizes,SIZES)):
        for name,cap in caps.items():
            assert 0 < block[name] < arb(cap), (name,block[name])
    # Expose the independently reconstructed Laurent basis to the leaf replay.
    return lattice_values, mat, rhs, solution, (cols,P,moment), (sizes,ops)


def check_finite(data):
    with ctx.workprec(384):
        assert arb(data["free"]).contains(arb(234)/1000)
        assert arb(data["gamma"]).contains(arb(2)/1000)
        finite, ops = data['finite'], data['operators']
        assert set(finite)==set(SIZES)|{'coefficients'} and set(ops)==set(LIMITS)
        for block,caps in ((ops,LIMITS),(finite,SIZES)):
            for key,cap in caps.items():
                assert 0 < arb(block[key]) < arb(cap), key
        rows=finite['coefficients']
        assert isinstance(rows,list) and len(rows)==2
        assert all(isinstance(row,list) and len(row)==23 for row in rows)
        recorded = [[arb(x) for x in row] for row in rows]
        assert all(x.is_finite() for row in recorded for x in row)
        assert all(sum(abs(x) for x in row[:-1]) < arb("1") for row in recorded)
        lattice_values, mat, rhs, solution, _, (sizes,reference_ops) = rebuild()
        for claims, reference in ((finite,sizes),(ops,reference_ops)):
            for key, value in reference.items():
                assert abs(arb(claims[key])-value) < arb("1e-30")*value, ("estimate",key)
        assert set(lattice_values)==set(data['lattice'])
        for name, exact in lattice_values.items():
            assert exact.overlaps(arb(data['lattice'][name])), name
        for i in (0,1):
            for j, x in enumerate(recorded[i]):
                assert solution[i][j].overlaps(x), ("coefficient",i,j)
            for j in range(20):
                residual = recorded[i][2+j] - rhs[i][j]
                residual += sum(mat[j,k]*recorded[1-i][2+k] for k in range(20))
                assert residual.contains(0), ("equation",i,j)
        derived = errors({k:arb(v) for k,v in ops.items()},
                         {k:arb(finite[k]) for k in SIZES})
        for name,value in derived.items():
            assert value.overlaps(arb(ops[name])) and value < arb(LIMITS[name]), name


from fractions import Fraction as Q
from functools import lru_cache
from math import comb
from flint import arb, acb, fmpq, ctx
import json
from pathlib import Path
import sys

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
    a, c = scale**6/(1440*lat["Z12"]), arb(0)
    gamma = num("0.002")
    assert 0 < a and 64/(12*lat["Z12"])>num(Q(5,12))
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
    def jets(q,side,j):
        t = num(q)
        V = [gauss(q,side,n,False) for n in range(j,j+3)]
        for amp,rate,_ in waves[side]:
            term = amp*(rate*t).exp()*rate**j
            for k in range(3):
                V[k] += term.real
                term *= rate
        return V

    def envelope(q,side,j,omit=False):
        t = num(q)
        return (gauss(q,side,j,True) + sum(abs(amp)*abs(rate)**j*(rate.real*t).exp()
                for amp,rate,is_p in waves[side] if not (omit and is_p))).upper()

    @lru_cache(maxsize=6000)
    def taylor(l,r,side,j):
        assert l<r and side in (0,1) and j in (0,2)
        mid,rad = (l+r)/2, num((r-l)/2)
        v,g,h = jets(mid,side,j)
        B = envelope(l,side,j+3)
        common = rad**2*(min(arb(0),h.lower())/2-rad*B/6)
        ans = (v-rad*abs(g)+common-error(l,j)).lower()
        if not j:
            active = (1,3,4,7,9,12,13)
            n = min(active,key=lambda p:abs(mid-p))
            val,slope,_ = jets(Q(n),side,0)
            remainder = error(min(l,Q(n)),2)*num(max(abs(l-n),abs(r-n)))**2/2
            other = v-val-num(mid-n)*slope-rad*abs(g-slope)+common-remainder
            ans = max(ans,other.lower())
        assert ans > 0, ("Taylor sign",l,r,side,j,ans)
        return ans

    s = Q(1,1000)
    mid = num(s)/2
    origin = gauss(s,1,0,False)-error(Q(0),0)
    for amp,rate,_ in waves[1]:
        origin += (amp*(rate*mid).exp()).real - mid*abs(amp)*abs(rate)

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
    return taylor,origin,near,far,tails


def replay(data):
    """Check each endpoint and value with explicit structure checks."""
    with ctx.workprec(384):
        taylor,origin,near,far,tails = formulas()
        compare("Fourier origin",origin,data["fourier_origin"],"0.4")
        compare("near sine",near,data["near_sine"],3)
        compare("periodic sine",far,data["full_sine"],"0.054")
        for (s,bounds),row,factor,cap in zip(tails,data["tails"],(3,"0.054"),
                                             ("0.00115","0.0000058"),strict=True):
            assert Q(row["from_s"])==s
            for i,(value,stored) in enumerate(zip(bounds,row["half"],strict=True)):
                assert value < num(cap) < num("0.002")*num(factor)
                compare(("tail",s,i),value,stored)
        checked = 0
        boxes = []
        for side,start in ((1,Q(1,1000)),(0,Q(1,2))):
            for n in (1,3,4,7,9,12,13):
                lo,hi = n-Q(1,16),n+Q(1,16)
                boxes += [(side,0,start,lo),(side,2,lo,hi)]
                start = hi
            boxes.append((side,0,start,Q(29,2)))
        for p,box in zip(data["profiles"],boxes,strict=True):
            side,order,start,end = box
            assert (p["side"],p["order"],Q(p["left"]),Q(p["right"]))==box
            assert p["leaves"]==len(p["cover"])>0
            vals=[]
            for cell in p["cover"]:
                a,b = Q(cell["a"]),Q(cell["b"])
                assert start==a<b<=end
                start=b
                key = a,b,side,order
                val = taylor(*key)
                compare(key,val,cell["lower"])
                vals.append(val)
                checked+=1
            assert start==end
            compare(("lowest",side,p["left"]),min(vals),p["lowest"])
        assert checked==201
        return checked

def audit(path,bits):
    data = json.loads(Path(path).read_bytes())
    assert data["bits"]==bits and data["passed"] is True
    check_finite(data)
    return replay(data)

if __name__=="__main__":
    for path,bits in zip(sys.argv[1:],(224,320),strict=True):
        n = audit(path,bits)
        print("PASS Laurent and joint solve at 384 bits for",bits,"on",n,"leaves")
