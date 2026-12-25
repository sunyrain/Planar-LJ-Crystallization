"""Exact constants and finite sanity tests for Sections 43-55. No optimizer."""
from fractions import Fraction as F
from itertools import product
from layers import TRIAL


def constants():
    # The l1 trial residual and the gap profile, also for a finite cutoff.
    a, w, z = F(".006"), F(".013"), F(".188")
    lo, hi, rt = F("1.06091"), F("1.061"), F("1.732")
    assert rt**2 < 3 < F("1.733")**2
    residual = 6*78*F(".00000117")+F(20, 3*32**3)
    assert F(sum(TRIAL), 10**15)+residual/78 < a
    assert 12*hi*(hi-1) < F(".78") and hi > lo
    assert (1+a)**6 < lo and 12*hi*(13*hi-7) < 100
    assert 1-(hi-1)**2 > F(".996")
    # The trace calculation of Section 40 with c=0.42.
    c = F(".42")
    assert c*(c+2) >= 1 and 8/(1-c) < 14
    assert F(".76")**2 < 1-c and F(".1")*F("1.733")/2/F(".95") < F(".092")
    shear = F(".092")
    assert (1-shear/2)**2+shear*(1-shear/2) <= 1
    assert 4 < 13*(F(".76")*(1-shear/2)-F("1.733")*shear)**2
    r0 = 1-a
    assert 12*hi*(13*hi/r0**6-7)/r0**8 < 100
    assert 12*hi*(14*hi/r0**6-8)/r0**9 < 110
    assert 110*2*a*4*w*w < F(".001")
    # Chord comparison with a 10 percent bound on bond changes.
    s, t = (1+a)**2, F("1.1")**2
    V = lambda x: lo**2/x**6-2*lo/x**3
    dV = 6*lo/s**4-6*lo**2/s**7
    assert 120*t**3 < 336*lo and 84*lo > 24*t**3
    assert 8*(V(t)-V(s)-dV*(t-s)) > 38*(t-s)**2
    m = F(".883")
    assert F(".2")/rt < F(".116") and 1-F(".116")-a*a/2 > m
    assert 4*hi*(m**-6-1+6*(m-1)) < 127*(1-m)**2
    assert F("3.75")**2 > 14
    assert (38*(1-F(".053")*F("3.75"))**2-F(".78")*14
            -127*z/3*(1+a*F("3.75"))**2 > 5)
    # Bounds on the force and derivative mismatch.
    assert a/rt < F(".004")
    assert 12*hi < 14*F(".996")**7 and 84*hi < 94*F(".996")**8
    gh, gk, hh, hk = map(F, ("3.33", "3.6", "214", "209"))
    assert 4/(3*rt) < F(".77")
    for weight, g, h in ((F(2, 3), gh, hh), (F(".77"), gk, hk)):
        assert 2*F(".78")+14*z*weight < g
        assert 200+94*z*weight/rt < h
    mcost = 3*a*gh+w*(2*gh+4*a*hh)
    ncost = 2*a*gk+w*(3*gk+2*a*hk)
    assert mcost < F(".214") and ncost < F(".217")
    # Twice the Taylor remainders.
    r = F("1.02")
    assert 12*lo/r**10*(14*lo/r**6-8) > 54
    assert 54*F(".85") == F("45.9")
    assert F(".78")+54*F(17, 3)*w*w < F(".832")
    assert F(".02")/(rt-F(".02")) < F(".012")
    assert 84*hi < 100*F(".988")**8
    assert 100*z/3*F("1.2") == F("7.52")
    assert 100*z/3*6*F(".012")**2 < F(".006")
    assert 6/rt < F("3.47") and 2+6/rt < 6 and (2+7/rt)*2/rt < 8
    assert F("45.9")-F("7.52")-F(".84")*26 > 16
    assert 30*43+38*6 == 1518 and 30*6+38*6 == 408
    for name, coef, lost, frozen, error, goal in (
        ("horizontal changes", 1518, 6/rt, ".498", ".2145", ".15"),
        ("column exits", 408, F(8), ".996", ".217", ".65"),
        ("other exits", 60, F(0), ".996", "0", ".65")):
        result = F(frozen)-F(error)-w*w/2*(F(".84")*coef+400*z*lost)
        assert result > F(goal)
        print(name, "lower bound", result, ">", goal)
    assert 24+2*hi/F(".855")**6*24*(F(1, 32)+F(1, 64)) < 32
    assert F(".6")/F("1.733") > F(".346")
    print("trace, chord, Taylor, reference, deletion and facet checks PASS")


def exceptional():
    eta = F(".008")
    ell = F("1.155")
    assert ell**2 > F(4, 3) and (1+2*ell)**2 < 11
    assert 2*(F(".1")+4*eta)+ell*(F(".1")+11*eta) < F(".5")
    assert F(".9")**6 > F("1.061")/2
    assert 38*F("1.06")**2+2*100+20*F(".78")*F("1.06") < 300
    assert 1-F(".006")**2/2-F(".883")-ell/10 > F(".0014")
    assert 4*F("1.061") < 272*F(".5")**6
    assert 272*ell*F(".188") < 43000*F(".0014")
    assert 300+10*(43000+64*25/eta) < 2500000
    print("arbitrary matching and exceptional chords PASS")


def columns():
    # Binary columns followed by a filled half-line. Test the two
    # exceptional windows and the monotone profile after arbitrary edits.
    profiles = []
    for bits in product((0, 1), repeat=8):
        seq = bits+(1,)*8
        exits = sum(x > y for x, y in zip(seq, seq[1:]))
        ranks = [i for i, x in enumerate(seq) if x]
        ranks = dict(zip(ranks, range(len(ranks))))
        for k in range(1, 6):
            down = sum(ranks.get(i+k) != j+k for i, j in ranks.items() if i+k < len(seq))
            up = sum(ranks.get(i-k) != (j-k if j >= k else None) for i, j in ranks.items())
            assert max(down, up) <= k*exits
        profiles.append((bits, [max(0, 6-ranks.get(i, 6)) for i in range(len(seq))]))
    for a, p in profiles:
        for b, q in profiles:
            assert sum(abs(x-y) for x, y in zip(p, q)) <= 12*sum(x != y for x, y in zip(a, b))
    print("256 columns, five offsets and 65536 ordered pairs PASS (examples only)")


def strips():
    # Direct tests with signed drift. The summed counts below are per period,
    # so a translated endpoint on the other side of the seam needs its shift.
    count = 0
    for P in (1, 2, 3):
        for K in (-2, 0, 2):
            for bits in product((0, 1), repeat=3*P):
                def occupied(j, i):
                    q, j = divmod(j, P)
                    i -= q*K
                    return bits[3*j+i] if 0 <= i < 3 else int(i >= 3)

                M = N = other = mixed = 0
                sites = [(j, i) for j in range(P) for i in range(-10, 14)]
                for j, i in sites:
                    x, y = occupied(j, i), occupied(j+1, i)
                    M += abs(x-y)
                    N += x*(1-occupied(j, i+1))
                    other += x*(1-occupied(j+2*(i % 2)-1, i+1))
                    for t in (-1, 1):
                        third = occupied(j+i % 2, i+t)
                        mixed += int(0 < x+y+third < 3)
                assert M >= abs(K) and mixed == M+2*P+2*N+2*other

                for k in range(4):
                    for h2 in range(-4+k % 2, 5, 2):
                        flux = 0
                        for j, i in sites:
                            col = j+(h2+i % 2-(i+k) % 2)//2
                            flux += occupied(col, i+k)-occupied(j, i)
                        assert 2*flux == 2*k*P-h2*K
                count += 1
    print(count, "tilted or horizontal strips, seam flux and mixed triangles PASS (examples only)")


if __name__ == "__main__":
    constants()
    exceptional()
    columns()
    strips()
