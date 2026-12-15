"""Rational checks of lattice sums, D.1 and the explicit trial in E.2/E.4.

The layer depth is the largest first-neighbour normal projection.
This code needs only standard Python. The estimate of alpha does not read
Appendix A or a numerical certificate.
All comparisons below use integers or Fractions. The comparisons are exact.
"""
from collections import Counter
from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise SystemExit("Run without -O or -OO.")


def verify():
    lo, hi = F("1.0605"), F("1.0611")
    t = F(3, 800)
    b_lo, b_hi = F(".866"), F(".867")
    assert 4*b_lo**2 < 3 < 4*b_hi**2
    # n = i^2 + ij + j^2 >= 3 max(i^2,j^2) / 4.
    assert 3*7**2 > 4*36
    multiplicity = Counter(i*i+i*j+j*j for i in range(-6, 7)
                           for j in range(-6, 7) if 1 < i*i+i*j+j*j < 36)
    assert sorted(multiplicity) == [3, 4, 7, 9, 12, 13, 16, 19, 21, 25, 27, 28, 31]
    assert all(multiplicity[n] == (12 if n in (7, 13, 19, 21, 28, 31) else 6)
               for n in multiplicity)
    # Sum through r < 6, including the first shell. For r >= 6 the
    # subharmonic disc average has tail 8/(q-2)*(11/2)^(2-q).
    def enclosure(q):
        part = 6+sum(F(count, n**(q//2)) for n, count in multiplicity.items())
        return part, part+F(8,q-2)*F(11,2)**(2-q)
    z6, z6_hi = enclosure(6)
    z12, z12_hi = enclosure(12)
    assert lo < z6/z12_hi < z6_hi/z12 < hi
    assert z6_hi < F("6.4")
    assert 30-12-28*(z6_hi-6) > 4  # D.1 after factoring out alpha > 1
    # Each orbit contains six vectors. Round sqrt(n) upwards.
    # For n=3 the two leading projections are (3*c +/- sqrt(3)*s)/2.
    # c^2+s^2=1, c>=sqrt(3)*s and the third is sqrt(3)*s<=c.
    # The coefficients in the sum x*(x-c) are 3/2 for both c^2 and s^2.
    assert 2*(F(3,2)**2-F(3,2)) == 2*F(3,4) == F(3,2)
    gain = F(0)
    for n, count in sorted(multiplicity.items()):
        r_up = F(1 + isqrt(n * 10**16 - 1), 10**8)
        moment = F(3, 2) if n == 3 else F(3*n, 2) - 2*r_up
        assert r_up**2 >= n and moment > 0 and hi < n**3
        gain += (count // 6) * (12 * lo / n**4) * (1 - hi/n**3) * moment
    assert gain > F(".42525") > F(".425")
    # At r=1 the tangential eigenvalue is negative throughout the step.
    # At r>=sqrt(3) the radial eigenvalue is nonpositive.
    assert (1+t)**6 < lo
    assert 0 < 156*hi**2 - 84*lo < F("86.6")
    assert 156*hi / 27 < 84 and 12*hi < 13
    assert 1-t > F(".855")
    # x is the positive projection of a first-shell unit vector.
    # The six angles give S2 = 3/2 and S4 = 9/8 by the cosine identities.
    # S3 <= sqrt(S2*S4) by Cauchy-Schwarz, while S1 <= 2.
    s2, s4, s3_upper = F(3, 2), F(9, 8), F(13, 10)
    assert s2*s4 < s3_upper**2 and 2*(s2-s4) == F(3, 4)
    # Sum x*(x+s)^2/(1+2*s*x+s^2) over x>0 for 0 <= s <= t.
    weighted = s3_upper + 2*t*(s2-s4) + 2*t*t
    curvature = F(433, 10)*weighted + F(13, 12)*(F("6.4")-6)
    assert curvature < 57
    saving = F(".425")*t - 57*t*t
    delta = F(91, 100000)
    assert saving == F(".0007921875") and saving > b_hi * delta
    gap = F(3, 1000)
    assert 4*F("3.14")*b_lo*delta**2 > gap**2
    print("PASS D.1/E.2: 1.0605 < alpha < 1.0611, Z6 < 6.4, symbol coefficient > 4")
    print("PASS E.2: 13 shells B > 0.42525, weighted Taylor coefficient < 57")
    print("PASS E.4: saving > 91/100000 per unit length, liminf gap > 3/1000")
    return gain, curvature, saving, delta


if __name__ == "__main__":
    verify()
