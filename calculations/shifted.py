"""Standalone certificate for the planar 12-6 interaction, Python 3.12.
Only external dependency: python-flint 0.9.0. All numeric inputs are generated.
Run python shifted.py --out shifted224.json. Keep assertions on.
The accompanying note gives the analytic justifications for these checks.
The interpolation basis follows OpenAI (2026); the signed splitting follows
M. J. Colbrook (2026). Neither their programs nor their output are read.
"""
import argparse
from collections import Counter
from fractions import Fraction as Q
from math import factorial, comb
from functools import lru_cache
from pathlib import Path
import json
from flint import arb, acb, arb_mat, fmpq, ctx

if not __debug__:
    raise SystemExit("Run without -O or -OO.")
ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument("--out", type=Path, default=Path("shifted224.json"))
ap.add_argument("--bits", type=int, default=224)
args = ap.parse_args()
assert 208 <= args.bits <= 512
ctx.prec = args.bits


def rat(x):
    x = Q(x)
    return arb(fmpq(x.numerator, x.denominator))


def fmt(x):
    return str(x)


def below(x, bound):
    assert x < rat(bound), (x, bound)
    return fmt(x)


pi = arb.pi()
b = arb(3).sqrt()/2
sig, tau = rat("0.34"), rat("0.54")
# These two coefficients are freely chosen rational numbers.
free = rat("0.15364")
Dq=Q(".445")
R=Q("1.31")
gamma = rat("0.0014365")
residues = [0, 1, 3, 4, 7, 9, 12, 13, 16, 19, 21, 25, 27, 28, 31]
assert sorted({(i*i+i*j+j*j) % 36 for i in range(36) for j in range(36)}) == residues
F = residues[1:11]
contact = F[:7]
T0 = sorted(i if i >= 25 else i+36 for i in residues)
data = {"bits": ctx.prec, "free": str(free), "gamma": str(gamma)}


@lru_cache(maxsize=10000)
def moments(s):
    t = pi*rat(s)/b
    e = (-t).exp()
    m = {-1: -(-t).ei(), 0: e/t}
    for k in range(1, 12):
        m[k] = (e+k*m[k-1])/t
    for k in range(-1, -6, -1):
        m[k-1] = (t*m[k]-e)/k
    assert all(x > 0 for x in m.values())
    return m


# Self-duality of the unit-area triangular theta function.
def lattice(q):
    norm_count = Counter(i*i+i*j+j*j for i in range(-8, 9) for j in range(-8, 9)
                         if 0 < i*i+i*j+j*j <= 36)
    assert 3*8**2 > 4*36
    a = rat(Q(1, q-1)-Q(1, q))
    for n, count in sorted(norm_count.items()):
        m = moments(n)
        a += count*(m[q-1]+m[-q])
    # For n>=37: number of representations <=9n, u^5<=exp(5(u-1)),
    # hence the two moments contribute <= 2 exp(-3.6 n)/(3.6 n - 5).
    assert pi/b > rat('3.6')
    rem = 6*(-rat('3.6')*37).exp()/(1-(-rat('3.6')).exp())
    assert 18*37/(rat("3.6")*37-5) < 6
    return (pi/b)**q*(a+arb(0, rem.abs_upper()))/factorial(q-1)


Z6, Z12 = lattice(3), lattice(6)
alpha = Z6/Z12
d = Z6*alpha
assert rat(".990193636287355187") < (-alpha.log()/6).exp() < rat(".990193636287355188")
assert rat("-3.382123478611066302") < -d/2 < rat("-3.382123478611066301")
assert rat("1.06091") < alpha < rat("1.061")
assert rat("6.764") < d < rat("6.765") and 12*d > 81
data["lattice"] = dict(Z6=fmt(Z6), Z12=fmt(Z12), alpha=fmt(alpha), d=fmt(d),
                        a=fmt((-alpha.log()/6).exp()), e=fmt(-d/2))
scale0=12*d
shift=rat(Dq)/scale0
A = pi**6/(1440*b**6*Z12)
B = pi**3/(12*b**3*Z6)
assert 0 < A < B
print("lattice", data["lattice"]["a"], data["lattice"]["e"], flush=True)


def laplace(s, side, j, bound=False):
    m = moments(s)
    h = 5 if side == 0 else -6
    l = 2 if side == 0 else -3
    growth = (pi*sig*rat(s)).exp()
    if bound:
        return growth*(pi/b)**j*(A*m[h+j]+B*m[l+j])
    return growth*sum(comb(j, i)*(pi*sig)**(j-i)*(-pi/b)**i
                      * (A*m[h+i]-B*m[l+i]) for i in range(j+1))


# Each trigonometric polynomial has frequencies j/18, -15 <= j <= 15.
# The half-step phase avoids every pole of the cardinal basis.
grid = [rat(Q(18*(2*k+1), 31)) for k in range(31)]
freq = [rat(Q(j, 18)) for j in range(-15, 16)]
samples = []
for s in grid:
    sc = [(pi*(s-n)/36).sin_cos() for n in residues]
    poly = arb(1)
    for sin, cos in sc:
        assert not sin.contains(0)
        poly *= (2*sin)**2
    row = []
    for sin, cos in sc[:11]:
        row.extend([poly*(pi/(36*sin))**2, poly*pi*cos/(36*sin)])
    samples.append(row + [poly])
transform = [[acb(0, -pi*f*s).exp()/31 for s in grid] for f in freq]
cols = [[sum((u*r[k] for u, r in zip(w, samples)), acb(0)) for w in transform]
        for k in range(23)]
# Reconstruction at independent points checks phase and ordering.
for s in (rat("0.27"), rat("3.125"), rat("21.125")):
    p = arb(1)
    for n in residues:
        p *= (2*(pi*(s-n)/36).sin())**2
    row = []
    for n in residues[:11]:
        sn, cs = (pi*(s-n)/36).sin_cos()
        row.extend([p*(pi/(36*sn))**2, p*pi*cs/(36*sn)])
    row.append(p)
    for v, col in zip(row, cols):
        z = sum(c*acb(0, pi*s*t).exp() for c, t in zip(col, freq))
        assert z.real.overlaps(v) and z.imag.contains(0)
for j in (1, 2):
    assert sum(u.abs_upper()*abs(pi*f)**j/factorial(j)
               for u, f in zip(cols[-1], freq)) < 123

# Weighted rates and coefficient multipliers for the direct and transformed
# Gaussians. A term (a, z) denotes a exp(z*s), with Re(z) <= 0.
def rates(t, f):
    d = acb(t, -f)
    return ((acb(1), pi*(sig-d)), (1/(b*d), pi*(sig-1/(b*b*d))))


fast = [rates(tau, f) for f in freq]
slow = [rates(sig, f) for f in freq]
kappa = pi/36


@lru_cache(None)
def node_data(n):
    p = 4*kappa**2
    delta = arb(0)
    for i in residues:
        if i == n % 36:
            continue
        sn, cs = (kappa*(n-i)).sin_cos()
        p *= (2*sn)**2
        delta += 2*kappa*cs/sn
    assert p > 0
    return p, delta


def pair(n, value, derivative):
    q, delta = node_data(n)
    return [value/q, (derivative-delta*value)/q]


def fourier_column(n, j):
    c = slow if j == 22 else fast
    values, slopes = [], []
    for z0, cell in zip(cols[j], c):
        lam, z = cell[1]
        # finite contacts divide by exp(-pi*tau*s)
        u = z+pi*(tau-sig)
        term = z0*lam*(n*u).exp()
        values.append(term.real)
        slopes.append((term*u).real)
    return pair(n, sum(values), sum(slopes))


def target(n, side):
    v = laplace(n, side, 0)
    w = laplace(n, side, 1)
    if n==1 and side==0:
        v+=shift*(pi*sig).exp()
        w+=shift*pi*sig*(pi*sig).exp()
    rate = pi*(tau-sig)
    return pair(n, v*(rate*n).exp(), (w+rate*v)*(rate*n).exp())


def one_norm(M):
    return max(sum(abs(M[i, j]) for i in range(M.nrows())).upper() for j in range(M.ncols()))


# The direct finite jet map is the identity. T maps the opposite side.
allcols = [[x for n in F for x in fourier_column(n, j)] for j in range(23)]
T = arb_mat(allcols[2:22]).transpose()
ident = arb_mat([[int(i == j) for j in range(20)] for i in range(20)])
rhs = []
for side in (0, 1):
    values = [x for n in F for x in target(n, side)]
    # The off-block is the transform of the OTHER side's fixed columns.
    values = [(1-2*side)*(v-gamma*slow0)-free*fast0
              for v, slow0, fast0 in zip(values,allcols[22],allcols[0])]
    rhs.append(arb_mat([[v] for v in values]))
plus = (ident+T).inv()
minus = (ident-T).inv()
np, nm = one_norm(plus), one_norm(minus)
assert np < rat("16.16") and nm < rat("3.89")
p = plus*(rhs[0]+rhs[1])
q = minus*(rhs[0]-rhs[1])
coeff = [[free, arb(0)]+[(p[j, 0]+sign*q[j, 0])/2 for j in range(20)]+[-sign*gamma]
         for sign in (1, -1)]
tot = max(sum(abs(x) for x in z[:-1]).upper() for z in coeff)
assert tot < rat("1.5")
for side in (0,1):
    for j in range(20):
        check = coeff[side][j+2]-rhs[side][j,0]
        check += sum(T[j,i]*coeff[1-side][i+2] for i in range(20))
        assert check.contains(0)
data["finite"] = dict(plus=fmt(np), minus=fmt(nm), norm=fmt(tot),
                      coefficients=[[fmt(x) for x in z] for z in coeff])
print("finite inverses", np, nm, "norm", tot, flush=True)
# The last two column types are rational after factoring out P. Their
# spectral masses on the two-sided bands (j-1)/18 <= |t| <= j/18.
def variations(j):
    w = arb(0)
    z = arb(0)
    for k in range(j,16):
        mass = cols[22][k+15].abs_upper() + cols[22][15-k].abs_upper()
        w += (pi/18)**2*(k-j+rat("0.5"))*mass
        z += (pi/18)*mass
    return w, z


W = [variations(j) for j in range(1,16)]
assert max(sum(a for a,_ in W),sum(a for _,a in W)) < 123


def transformed_par(k,v,j):
    # X is decreasing in t. Bound amplitudes on the closed band by
    # their left endpoint and exponential decay by the right endpoint.
    hi = rat(Q(j,18))
    lo = rat(Q(max(0,j-1),18))
    X = 1/(b*b*(k*k+lo*lo))
    E = pi*(k/(b*b*(k*k+hi*hi))-v)
    assert E > 0
    deriv = pi*(v*v+(rat(Q(4,3))-2*k*v)*X).sqrt()
    return X.sqrt(), deriv, E


def exchange(k, finite_rows, j, band):
    v = tau if finite_rows else sig
    if band:
        lam, rate, decay = transformed_par(k,v,j)
    else:
        u = rat(Q(j,18))
        a = acb(k,-u)
        lam = (1/(b*a)).abs_upper()
        expn = pi*(v-1/(b*b*a))
        rate, decay = expn.abs_upper(), -expn.real
        assert decay > 0
    total = arb(0)
    for n in (F if finite_rows else T0):
        q, delta = node_data(n)
        total += (1+abs(delta)+rate)*lam*(-decay*n).exp()/q
    if not finite_rows:
        total /= 1-(-36*decay).exp()
    return total


def rational_input(finite_rows):
    costs = [exchange(sig,finite_rows,j,True) for j in range(1,16)]
    return max(sum(w[d]*c for w,c in zip(W,costs)).upper() for d in (0,1))


def trig_input(slow_column):
    costs = [exchange(sig if slow_column else tau,False,abs(j),False) for j in range(-15,16)]
    return max(sum(v.abs_upper()*u for v,u in zip(col,costs)).upper()
               for col in (cols[-1:] if slow_column else cols[:-1]))


bf, bt = rational_input(True), rational_input(False)
ct, cp = trig_input(False), trig_input(True)
repeat = (1+pi*(tau-sig))/((36*pi*(tau-sig)).exp()-1)
# The target at n>=25 in tail-coefficient units decays at least
# as exp(-pi(1/b-sig)*(n-25)) times the envelope at 25.
step = (-pi*(1/b-sig)).exp()
target_unit = max(((1+abs(node_data(n)[1]))/node_data(n)[0]).upper() for n in residues)
raw = [target_unit*(laplace(25,side,0,True)+laplace(25,side,1,True))/(1-step)
       for side in (0,1)]
r0 = max(x.upper() for x in raw)
print("blocks", *(float(x) for x in (bf,bt,ct,cp,repeat,r0)),flush=True)
beta = ct + repeat
# Max of the two l1 norms, not their sum. At a tail-free input,
# the exact finite solve has NO uncancelled finite jets.
contraction = bt+beta*(np+nm)*bf
residual = tot*beta + gamma*cp + r0
assert contraction < 1
dwt = residual/(1-contraction)
dwf = (np+nm)*bf*dwt
print("contraction, tail, finite", *(float(x) for x in (contraction,dwt,dwf)),flush=True)
df = rat("4.5e-6")
dt = rat("5.9e-10")
data["operators"] = dict(B=below(bf,376), D=below(bt,"2.5e-8"),
                         C=below(ct,"7e-15"), Cp=below(cp,"1.27e-7"),
                         repeat=below(repeat,"2.45e-10"), target=below(r0,"1.1e-28"),
                         contraction=below(contraction,"1.9e-6"),
                         tail=below(dwt,"5.9e-10"), finite=below(dwf,"4.5e-6"))

terms = [[], []]
for side in (0, 1):
    for j in range(31):
        for mode in (0, 1):
            v = coeff[side ^ mode]
            weight = sum(v[k]*cols[k][j] for k in range(22))
            for multiplier, atoms in ((weight, fast), (v[22]*cols[22][j], slow)):
                scale, z = atoms[j][mode]
                if atoms is slow and mode == 0:
                    z = acb(0, pi*freq[j])  # exact cancellation of the damping
                assert z.real <= 0
                terms[side].append(((2*side-1)*multiplier*scale, z))
for t in (sig, tau):
    # |lambda| and |z| attain their maxima at zero frequency. Re(-z) is
    # minimal at the endpoint. The modulus assertion follows by squaring.
    assert 1/(b*b) - 2*t*sig > 0
    assert 1/(b*t) < 4 and pi*(1/(b*b*t)-sig) < 14
    assert pi*(t/(b*b*(t*t+rat(Q(25,36))))-sig) > rat('.6')


@lru_cache(maxsize=16000)
def error(left, order):
    a = rat(left)
    total = arb(0)
    for mode in (0, 1):
        multiplier = [c.abs_upper()*z.abs_upper()**order*(a*z.real).exp()
                      for c, z in (cell[mode] for cell in fast)]
        total += max(sum(t*v.abs_upper() for t, v in zip(multiplier, col)).upper()
                     for col in cols[2:22])
    return (df*total + dt*123*((pi*5/6)**order
            + 4*14**order*(-3*a/5).exp())).upper()


@lru_cache(maxsize=16000)
def deriv(s, side, j):
    u = rat(s)
    return laplace(s, side, j) + sum((a*z**j*(z*u).exp()).real for a, z in terms[side])


def uniform(left, side, j):
    a = rat(left)
    return (laplace(left, side, j, True)
            + sum(v.abs_upper()*z.abs_upper()**j*(a*z.real).exp()
                  for v, z in terms[side])).upper()


def lower(a, b1, side, order, anchored=False):
    # Keep the constant, linear and quadratic terms at the midpoint.
    # The third-order remainder uses a one-sided decreasing envelope.
    mid = (a+b1)/2
    r = rat((b1-a)/2)
    val, slope, second = (deriv(mid, side, order+j) for j in range(3))
    rem = uniform(a, side, order+3)*r**3/6
    common = min(arb(0), second.lower())*r**2/2-rem
    lo = val.lower()-r*slope.abs_upper()+common-error(a, order)
    if anchored:
        assert order == 0
        node = min(contact if side else contact[1:], key=lambda n: abs(mid-n))
        jet = deriv(node, side, 1)
        val2 = val - deriv(node, side, 0) - rat(mid-node)*jet
        rr = rat(max(abs(a-node), abs(b1-node)))
        alt = val2.lower()-r*(slope-jet).abs_upper()+common
        alt -= error(min(a, node), 2)*rr**2/2
        return max(alt.lower(), lo.lower())
    return lo.lower()
def cover(left, right, side, order, multiplier=None, target=0):
    todo = [(Q(left), Q(right), 0)]
    cert = []
    while todo:
        a, b1, level = todo.pop()
        base = lower(a, b1, side, order, not order)
        check = base if multiplier is None else base*multiplier(b1)
        if check > rat(target):
            cert.append({"a": str(a), "b": str(b1), "lower": str(check.lower())})
        else:
            if level >= 23:
                raise ArithmeticError((side, a, b1, order, check))
            m = (a+b1)/2
            todo.extend([(m, b1, level+1), (a, m, level+1)])
    p = Q(left)
    for row in cert:
        assert Q(row["a"]) == p < Q(row["b"])
        assert arb(row["lower"]) > rat(target)
        p = Q(row["b"])
    assert p == Q(right)
    return dict(side=side, order=order, left=str(left), right=str(right), leaves=len(cert),
                lowest=str(min(arb(i["lower"]).lower() for i in cert)), cover=cert)


# At the Fourier origin the exponential part is bounded from below by its
# midpoint value minus its derivative envelope times half the interval width.
s0 = Q(1, 1000)
d = rat(s0)/2
origin_deriv = laplace(s0, 1, 1) - error(Q(0), 1)
for c, z in terms[1]:
    origin_deriv += (c*z*(d*z).exp()).real - d*c.abs_upper()*z.abs_upper()**2
assert origin_deriv > 0
# After the analytic proof supplies J_T(0)=0, J_R(n)=J_T(n)=0
# and their positive-node derivative identities, strict signs follow.
families = []
for side in (1, 0):
    start = R**2 if not side else s0
    for node in (contact if side else contact[1:]):
        lo = node-Q(1, 16)
        hi = node+Q(1, 16)
        families.append(cover(start, lo, side, 0))
        families.append(cover(lo, hi, side, 2))
        start = hi
    families.append(cover(start, Q("14.5"), side, 0))
    print("weighted profile", side, "intervals", sum(x["leaves"] for x in families
          if x["side"] == side), flush=True)


def sine_product(x):
    out = arb(1)
    for i in residues:
        out *= (2*(kappa*(x-i)).sin())**2
    return out


def barrier(lo,hi,roots,threshold):
    cand = []
    for j,n in enumerate(roots):
        left = lo if not j else max(lo, Q(n+roots[j-1],2))
        right = hi if j+1==len(roots) else min(hi,Q(n+roots[j+1],2))
        assert left <= right
        for x in (left,right):
            value = node_data(n)[0] if x==n else sine_product(rat(x))/rat((x-n)**2)
            assert value > rat(threshold), (n,x,value)
            cand.append(value.lower())
    return min(cand)


# nearest-node sine quotient, on one period and a short joining band
small_p = barrier(Q("14.5"),Q(23),[16,19,21],3)
global_p = barrier(Q(0),Q(36),residues+[36],".054")
print("quotient",float(small_p),float(global_p),flush=True)
far = []
for s, hmin in [(Q("14.5"),Q(3)),(Q(23),Q(".054"))]:
    vals=[]
    for side in (0,1):
        # Exclude only direct slow P, which is exactly gamma*P(s)
        # on both sides. Include all unknown rational-column errors.
        half = (laplace(s,side,2,True)+error(s,2)+
                sum(c.abs_upper()*z.abs_upper()**2*(z.real*rat(s)).exp()
                    for i,(c,z) in enumerate(terms[side]) if i%4 != 1))/2
        print("tail",s,side,float(half),float(gamma*rat(hmin)),flush=True)
        assert half < gamma*rat(hmin)
        vals.append(fmt(half))
    far.append(dict(from_s=str(s), half=vals, barrier=fmt(gamma*rat(hmin))))
# For W = D + g_D use J + D/(12d)*exp(pi*sig*s) on s in [.855^2,1.31^2].
# Its exact value and derivative vanish at 1.
@lru_cache(maxsize=50000)
def jet(s,n):
    return deriv(s,0,n)+shift*(pi*sig*rat(s)).exp()*(pi*sig)**n

def lower_w(a,c,order=0):
    mid=(a+c)/2
    h=rat((c-a)/2)
    v,p,t=[jet(mid,n+order) for n in range(3)]
    rem=(uniform(a,0,order+3)+shift*(pi*sig*rat(c)).exp()*(pi*sig)**(order+3))*h**3/6
    rest=min(arb(0),t.lower())*h**2/2-rem
    val=v.lower()-h*p.abs_upper()+rest-error(a,order)
    if not order:
        x=v-jet(Q(1),0)-rat(mid-1)*jet(Q(1),1)
        y=p-jet(Q(1),1)
        z=error(min(a,Q(1)),2)*rat(max(abs(a-1),abs(c-1)))**2/2
        val=max(val.lower(),(x.lower()-h*y.abs_upper()+rest-z).lower())
    return (val*scale0*(-pi*sig*rat(c)).exp()).lower() if val>0 else arb(-1000)

def margin(left,right,kind):
    left,right=Q(left)**2,Q(right)**2
    todo=[(left,right,0)]
    leaves=[]
    while todo:
        a,c,j=todo.pop()
        l,h=rat(a).sqrt(),rat(c).sqrt()
        if kind=='jet':
            # on central interval, integrate the weighted second derivative 
            v=lower_w(a,c,2)
            m=v*(l+1)**2*l**8/2-36
        elif kind=='outer':
            # g(t) >= - (1-t/sqrt2)^2/(t/sqrt2)^8 on [sqrt2*.855, 1.31]
            v=lower_w(a,c)-rat(Dq)
            x=(rat(c)/2).sqrt()
            assert x<1
            m=v+(1-x)**2/x**8
        else:
            v=lower_w(a,c)
            m=v*l**8-36*max((l-1).abs_upper(),(h-1).abs_upper())**2
        if m>0:
            leaves.append([str(a),str(c),str(m.lower())])
        else:
            if j>=28: raise ArithmeticError((kind,a,c,m))
            q=(a+c)/2
            todo.extend([(q,c,j+1),(a,q,j+1)])
    p=left
    for x,y,m in leaves:
        assert p==Q(x)<Q(y) and arb(m)>0
        p=Q(y)
    assert p==right
    print('profile',kind,len(leaves),flush=True)
    return dict(kind=kind,left=str(left),right=str(right),cover=leaves)

tests=[margin(".855",".999","left"),margin(".999","1.001","jet"),
       margin("1.001","1.31","right"),margin("1.2091","1.31","outer")]
assert Q("1.2091")**2 < 2*Q(".855")**2 and R**2<2*Q(".93")**2
data.update(D=str(Dq),R=str(R),fourier_origin=fmt(origin_deriv.lower()),
            profiles=families,near_sine=fmt(small_p),full_sine=fmt(global_p),
            tails=far,margins=tests,passed=True)
args.out.write_bytes((json.dumps(data,indent=2)+"\n").encode())
print("PASS")
