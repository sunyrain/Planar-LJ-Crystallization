"""Rational implications of A.1 for the explicit trial in E.2 and E.4.

Reconstructed from the six-page review of 15 December 2026. No certificate
or numerical library is read. A.1 supplies the input bounds on alpha and d0.
All comparisons below use integers or Fractions. Floats are for display only.
"""
from collections import Counter
from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise SystemExit("Run without -O or -OO.")


def verify():
    lo, hi = F("1.06091"), F("1.061")
    t = F(1, 400)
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
    # Positive projections only. Factor 1/2 is Taylor's remainder.
    curvature = F(87, 2)*(F(3, 2) + 4*t + 3*t*t) + F(13, 4)*(F("6.4")-6)
    assert curvature == F("66.985815625") < 68
    saving = F(".35")*t - 68*t*t
    delta = F(1, 2000)
    assert saving == F(".00045") and saving > b_hi * delta
    # The classical lower bound pi > 3.14 suffices.
    gap = F("0.0016")
    assert 4*F("3.14")*b_lo*delta**2 > gap**2
    print(f"PASS E.2: nine shells B > {float(gain):.7f} (rounded for display), "
          f"Taylor coefficient <= {float(curvature):.9f}")
    print("PASS E.4: saving > 1/2000 per unit length, liminf gap > 0.0016")
    return gain, curvature, saving, delta


if __name__ == "__main__":
    verify()
