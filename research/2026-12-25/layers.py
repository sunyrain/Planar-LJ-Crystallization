"""Certified surface energy for the primitive horizontal period.

This uses only integers and rationals and the interval operations in surface.py.
The twelve sample gaps are inputs to a residual bound, not assumed minimizers.
"""
from fractions import Fraction as F
from surface import B, PI, Q, I, iv, expneg, poly, up, down
from functools import lru_cache


@lru_cache(maxsize=1)
def large_y():
    # Each nonconstant term is decreasing. Check the cutoff once.
    v = 22*PI
    for j in (3, 4, 6, 7):
        assert (4*PI*poly(j, v)*expneg(v)/11**(2*j-1)).h < down("1e-21")
    return iv("-1e-21", "1e-21")


def rows(y, parity, indices):
    if y.l >= 11*Q:
        return [PI*poly(j, iv(0))/y**(2*j-1)+large_y() for j in indices]
    assert y.l >= down(".85") and y.h < 111*Q//10
    v = 2*PI*y
    ratio = expneg(v)
    assert ratio.h < down(".007")
    values = [poly(j, iv(0)) for j in indices]
    for m in range(1, 13):
        factor = 2*(-1)**(m*parity)*ratio**m
        for a, j in enumerate(indices):
            values[a] += factor*poly(j, m*v)
    # Bound exp(-13v) as one factor before multiplying large polynomials.
    # At m >= 13 the next term has ratio at most .007*(14/13)^6.
    assert F(".007")*F(14, 13)**6 < F(1, 2)
    for a, j in enumerate(indices):
        err = 4*poly(j, 13*v)*ratio**6*ratio**7
        values[a] = PI*(values[a]+I(-err.h, err.h))/y**(2*j-1)
    return values


M = 4096
K = 128
N = 32
TRIAL = [4652002581952, 592066956059, 136490208259, 45199930013,
         18853151217, 9176552962, 4980830769, 2930398455, 1834143833,
         1205579658, 824083965, 576578237]


def compute():
    # Row sums on the unperturbed half lattice, before inserting alpha.
    base = [None]+[rows(k*B, k % 2, (3, 6, 4, 7) if k <= K else (3, 6))
                   for k in range(1, M+1)]
    z = []
    for h, j in enumerate((3, 6)):
        flat = sum(iv(1)/m**(2*j) for m in range(1, M+1))
        flat += iv(0, F(1, (2*j-1)*M**(2*j-1)))
        total = sum(s[h] for s in base[1:])
        tail = ((1/(M*B)+F(6, 5))/B**(2*j-1))/((2*j-2)*M**(2*j-2))
        z.append(2*(total+flat+I(0, tail.h)))
    a = z[0]/z[1]
    assert a.inside("1.06091", "1.061") and z[0].h < down("6.376")
    C = PI/(216*B*z[0])
    stiffness = 18*a*z[0]
    loss = stiffness*(3*C/B**3)**2/14
    print("Z6", z[0], "alpha", a, "\nnormal coefficient", C, "loss", loss)

    def cost(data):
        return a**2*data[1]-2*a*data[0]

    def force(y, data):
        return 12*a*y*(data[2]-a*data[3])

    frozen = -sum(k*cost(base[k]) for k in range(1, M+1))/2
    assert (2*a*(1/(M*B)+F(6, 5))/B**5).h < 12*Q
    frozen += iv(0, F(2, M**3))
    assert (13*(1/(B*2)+1)/B**6).h < 70*Q
    assert (90*(1/(B*2)+1)/B**7).h < 600*Q
    u = [iv(F(v, 10**15)) for v in TRIAL]
    assert len(u) == 12 and sum((i+1)*t for i, t in enumerate(u)).h < down(".01")
    assert all((B+t).inside(".85", ".88") for t in u)
    residual = [iv(0) for _ in range(N)]
    change = iv(0)
    for k in range(1, K+1):
        old = force(k*B, base[k])
        for i in range(N):
            residual[i] -= max(0, k-i-1)*old
        for j in range(len(u)):
            y = k*B+sum(u[j:j+k])
            data = rows(y, k % 2, (3, 6, 4, 7))
            change += cost(data)-cost(base[k])
            delta = force(y, data)-old
            for i in range(j, min(j+k, N)):
                residual[i] += delta

    change += iv(0, F(7, 50*K**5))
    r2 = sum((r.mag()+F(35, K**4))**2 for r in residual)+F(400, 7*N**7)
    minimum = frozen+change+iv(-r2/140, 0)
    saving = -change+iv(0, r2/140)
    print("frozen", frozen, "\nprimitive", minimum, "\nsaving", saving)
    print("squared residual at most", iv(r2))
    assert C.inside(".00263405", ".00263406")
    assert loss.inside(".00128", ".00130")
    assert frozen.inside("1.29019938", "1.29019939")
    assert minimum.inside("1.2888727119", "1.2888727121")
    assert r2 < F(78)**2 * F("0.00000117")**2
    assert loss.inside(".00128728035", ".00128728036")
    for x, z in zip(u, [4652, 592, 136, 45, 19, 9]):
        assert (10**6*x-z).mag()+F("1.17") < 2
    assert saving.inside(".0013266704", ".0013266706")
    return minimum


if __name__ == "__main__":
    compute()
