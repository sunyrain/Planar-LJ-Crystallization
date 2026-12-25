"""Interval bracket for the appearance of a complete outer row.

No floating-point optimizer or precomputed value of alpha is required.
Run from the directory containing surface.py and layers.py.
"""
from fractions import Fraction as F
from surface import B, Q, I, iv, down, up
from layers import TRIAL, rows


def alpha():
    # Same base sums and integral remainder as Section 38.
    m = 4096
    sums = []
    data = [rows(k*B, k % 2, (3, 6)) for k in range(1, m+1)]
    for index, j in enumerate((3, 6)):
        flat = sum(iv(1)/k**(2*j) for k in range(1, m+1))
        flat += iv(0, F(1, (2*j-1)*m**(2*j-1)))
        tail = ((1/(m*B)+F(6, 5))/B**(2*j-1))/((2*j-2)*m**(2*j-2))
        sums.append(2*(flat+sum(d[index] for d in data)+I(0, tail.h)))
    value = sums[0]/sums[1]
    assert value.inside("1.06091", "1.061")
    return value


def addition(a, shift, trial, side=0):
    # Trial height above the upper substrate row is b+trial.
    inc, d = iv(0), iv(0)
    n = 512
    assert F(0) <= shift <= F(".01") and trial > 0
    assert (B+trial).inside(".85", ".88")
    assert side in (-1, 0, 1)
    # With side nonzero, enclose every gap of the relaxed substrate.
    # The uniform error for each gap also covers indices beyond the trial.
    tol, height = F(".00000117"), F(0)
    for k in range(1, n+1):
        if k > 1 and side:
            gap = F(TRIAL[k-2], 10**15) if k-2 < len(TRIAL) else F(0)
            height += max(F(0), gap+side*tol)
        y = k*B+trial+(height if side else (shift if k > 1 else 0))
        old = rows(k*B, k % 2, (3, 6))
        new = rows(y, k % 2, (3, 6, 4, 7))
        inc += a**2*(new[1]-old[1])-2*a*(new[0]-old[0])
        d += 12*a*y*(new[2]-a*new[3])
    error = F(70, 5*n**5)
    d += iv(0, error)
    if side:
        assert F(sum(TRIAL), 10**15) < F(".006")
        inc += iv(0, (F(".006")+trial)*error+70*tol/(4*n**4))
    else:
        inc += iv(0, (shift+trial)*error)
    return inc+iv(-d.mag()**2/14, 0)


def main():
    a = alpha()
    lo, hi = F(".00264463157"), F(".00264463159")
    d = F(".00467976641")
    left, right = addition(a, lo, d), addition(a, hi, d)
    ideal = addition(a, F(0), F(".00464378463"))
    print("alpha", a)
    print("added cost at left and right", left, right)
    print("added cost at zero", ideal)
    assert (10**12*left).inside("-4.70", "-4.68")
    assert (10**12*right).inside("5.12", "5.14")
    assert ideal.inside("-.00130360667", "-.00130360664")
    print("fixed substrate coverage transition PASS")
    lower, upper = [addition(a, F(0), F(".00470740611"), side=i) for i in (-1, 1)]
    print("cost on already relaxed substrate bounded by", lower, upper)
    assert lower.l > down(".001012") and upper.h < up(".001014")
    print("relaxed substrate margin PASS")
    # Only the upper endpoints are used here. They enclose the cost of
    # the specified trial, including all deeper rows.
    g, h = F(".00018"), F(".00426")
    trial_upper = addition(a, F(0), g).h+addition(a, g, h).h
    assert (2*B+g+h).h < down("1.7365")
    assert trial_upper < -up(".00130605")
    assert ideal.l-trial_upper > up(".0000024")
    print("two-row trial upper bound PASS", F(trial_upper, Q))


if __name__ == "__main__":
    main()
