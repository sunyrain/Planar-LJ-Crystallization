"""Independent A.1--A.4 calculation using Laurent multiplication.

No import of shifted.py or precomputed columns. Run by audit.py with assertions
enabled. A finer theta cutoff and Laurent products replace the sample grid.
The independently computed bounds and the recorded upper estimates need
not be identical. Check the caps in both calculations and compare the actual
solution intervals and all 40 residuals, not just the coefficient norms.
"""
from collections import Counter
from functools import lru_cache
from math import factorial
from flint import arb, acb, arb_mat, ctx, fmpq

if not __debug__:
    raise SystemExit("Assertions must be enabled")

LIMITS = dict(B="376", D="2.5e-8", C="7e-15", Cp="1.27e-7", repeat="2.45e-10",
              target="1.1e-28", contraction="1.9e-6", tail="5.9e-10", finite="4.5e-6")
SIZES = dict(plus="16.16", minus="3.89", norm="1.50")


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
    rhs = sizes['norm']*mix + arb(fmpq(14365, 10**7))*base['Cp'] + base['target']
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
    free, gamma = arb(15364)/100000, arb(14365)/10**7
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
    a, c = scale**6/(1440*z12), scale**3/(12*z6)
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

    def rhs_jets(l, k, positive):
        out = []
        for n in F:
            val = a*moment(n,l)-c*moment(n,k)
            slope = -scale*(a*moment(n,l+1)-c*moment(n,k+1))
            if n==1 and positive:
                val += arb(89)/(200*12*d)
            factor = (pi*tau*n).exp()
            out.extend(coords(n, factor*val, factor*(slope+pi*tau*val)))
        return out

    mat = arb_mat([image(col,tau) for col in cols[2:]]).transpose()
    fixed, slow = image(cols[0],tau), image(P,sig)
    rhs = []
    for sign, tgt in [(1,rhs_jets(5,2,True)),(-1,rhs_jets(-6,-3,False))]:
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
        assert data["D"]=="89/200" and data["R"]=="131/100"
        assert arb(data["free"]).contains(arb(15364)/100000)
        assert arb(data["gamma"]).contains(arb(14365)/10**7)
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
        assert all(sum(abs(x) for x in row[:-1]) < arb("1.50") for row in recorded)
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
