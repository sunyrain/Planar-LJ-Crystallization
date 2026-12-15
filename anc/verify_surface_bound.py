"""Rational implications of A.1 for the explicit trial in E.2 and E.4.

The nine-shell trial follows the review of 15 December 2026. No certificate
or numerical library is read. A.1 supplies the input bounds on alpha and d0.
All comparisons below use integers or Fractions. The comparisons are exact.
"""
from collections import Counter
from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise SystemExit("Run without -O or -OO.")


def verify():
    lo, hi = F("1.06091"), F("1.061")
    t = F(3, 1000)
    b_lo, b_hi = F(".866"), F(".867")
    assert 4*b_lo**2 < 3 < 4*b_hi**2
    assert F("6.765") / lo < F("6.4")  # Z6 = d0 / alpha
    # n = i^2 + ij + j^2 >= 3 max(i^2,j^2) / 4.
    assert 3*6**2 > 4*21
    multiplicity = Counter(i*i+i*j+j*j for i in range(-5, 6)
                           for j in range(-5, 6) if 1 < i*i+i*j+j*j <= 21)
    assert sorted(multiplicity) == [3, 4, 7, 9, 12, 13, 16, 19, 21]
    assert all(multiplicity[n] == (12 if n in (7, 13, 19, 21) else 6)
               for n in multiplicity)
    # Each orbit contains six vectors. Round sqrt(n) upwards.
    gain = F(0)
    for n, count in sorted(multiplicity.items()):
        r_up = F(1 + isqrt(n * 10**16 - 1), 10**8)
        moment = F(3*n, 2) - 2*r_up
        assert r_up**2 >= n and moment > 0 and hi < n**3
        gain += (count // 6) * (12 * lo / n**4) * (1 - hi/n**3) * moment
    assert gain > F(".35144") > F(".35")
    # At r=1 the tangential eigenvalue is negative throughout the step.
    # At r>=sqrt(3) the radial eigenvalue is nonpositive.
    assert (1+t)**6 < lo
    assert 0 < 156*hi**2 - 84*lo < 87
    assert 156*hi / 27 < 84 and 12*hi < 13
    assert 1-t > F(".855")
    # x is the positive projection of a first-shell unit vector.
    # The six angles give S2 = 3/2 and S4 = 9/8 by the cosine identities.
    # S3 <= sqrt(S2*S4) by Cauchy-Schwarz, while S1 <= 2.
    s2, s4, s3_upper = F(3, 2), F(9, 8), F(13, 10)
    assert s2*s4 < s3_upper**2 and 2*(s2-s4) == F(3, 4)
    # Sum x*(x+s)^2/(1+2*s*x+s^2) over x>0 for 0 <= s <= t.
    weighted = s3_upper + 2*t*(s2-s4) + 2*t*t
    curvature = F(87, 2)*weighted + F(13, 4)*(F("6.4")-6)
    assert curvature == F("57.948658") < 58
    assert gain > F(".351")
    saving = F(".351")*t - 58*t*t
    delta = F(61, 100000)
    assert saving == F(".000531") and saving > b_hi * delta
    # Compare squares to avoid rounding either square root.
    gap = F(1, 500)
    assert 4*F("3.14")*b_lo*delta**2 > gap**2
    print("PASS E.2: nine shells B > 0.35144, weighted Taylor coefficient < 58")
    print("PASS E.4: saving > 61/100000 per unit length, liminf gap > 1/500")
    return gain, curvature, saving, delta


if __name__ == "__main__":
    verify()
