"""Alternative qualitative flux bound. Python 3.10+ and SymPy only.

Use rational polynomials on unit cubes, then transform one axis at a time
to Bernstein form with a common positive integer scale per axis.
"""
from collections import defaultdict
from pathlib import Path
import json
from hashlib import sha256
from math import comb, lcm
import sympy as sp

R = sp.Rational
t, d, z, u, v, w = sp.symbols("t d z u v w")
MINIMA = json.loads(Path(__file__).with_name("flux_minima.json").read_text(encoding="utf-8"))
C = R(39, 10)
a = R(1, 5)


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def positive_bernstein(poly, degrees, label):
    """For each axis expand x^i = sum_j binom(j,i)/binom(n,i) b_j^n."""
    require(all(i <= n for i,n in zip(poly.degree_list(),degrees)), label + " degree")
    denominator, integral = poly.clear_denoms(convert=True)
    coeff = {idx:int(val) for idx,val in integral.terms()}
    for axis,n in enumerate(degrees):
        common = lcm(*(comb(n,i) for i in range(n+1)))
        denominator *= common
        new = defaultdict(int)
        for key,num in coeff.items():
            i = key[axis]
            scale = (common // comb(n,i))*num
            for j in range(i,n+1):
                new[key[:axis]+(j,)+key[axis+1:]] += scale*comb(j,i)
        coeff = new
    size = 1
    for n in degrees:
        size *= n+1
    require(len(coeff) == size and min(coeff.values()) > 0, label + " positivity")
    witness = MINIMA[label]
    low = min(coeff.values())
    require(witness["count"] == size and R(low, denominator) == R(witness["minimum"]) and
            coeff[tuple(witness["index"])] == low, label + " independent minimum")
    digest = sha256()
    for key in sorted(coeff):
        digest.update((str(R(coeff[key], denominator)) + "\n").encode("ascii"))
    require(digest.hexdigest() == witness["sha256"], label + " coefficient digest")
    return size


def B(x):
    return x**2*(34-140*x+235*x**2)


def T(h,q):
    return h**5-5*h**3*q+5*h*q**2


def ramp(r):
    return -R(6200,5161)*(r**2-R(6,5))


def g(r):
    return R(".61")+R("4.35")*(r-R("1.095"))


def scalar_checks():
    for lo,hi,k in [(".855",".93",32),(".93","1.09545",36)]:
        x = R(lo)+(R(hi)-R(lo))*u
        p = C*k-x**8*(1+x)**2*(34-140*(x*x-1)+235*(x*x-1)**2)
        positive_bernstein(sp.Poly(p,u), (14,), f"short_{k}")
    require(R("1.095")**2 < 1+a < R("1.09545")**2, "breakpoint")
    for x in (R("1.095"),R("1.31")):
        require(21*x*x-56*x+36 < 0, "concavity")
        require(C*36*(x-1)**2 >= x**8*g(x), "linear lower bound")
        require(g(x)+ramp(x) > R(".60"), "ramp slack")
    require(ramp(R("1.31")) == -R(".62"), "ramp join")
    require(C*R(".445") > R("1.735") > R(".62") + R(".60"), "long budget")
    require(1+R("6.25")/(4*R("15.4")) < R("1.11") < 2*C*R(".445"), "hull")
    require(1-R("2.5")*(R(".855")**2-1)-B(-a) < -1, "small short side")

    # Upper bounds for (1.1)^(3/2) and (1.044)^(3/2) via rational squares.
    require(2*R("10.607")**2 > 15**2 and R("1.166")**2 > R("1.357"), "Fourier factors")
    require(R("1.154")**2 > R("1.1")**3 and R("1.067")**2 > R("1.044")**3,
            "Fourier powers")
    for m3,p in [(1,R(".157")),(R("1.154"),R(".1")),(R("1.057"),R(".157"))]:
        require(R("10.607")*m3+R("22.5")*p*R("1.166") < R("15.4"), "short bound")
    # Orbit representatives in a 30 degree sector, plus the disk-average tail.
    b = R(".866")
    require(R("1.732")**2 < 3 and R("2.645")**2 < 7, "shell radii")
    M = (1+R("2.122")*(1/(9*R("1.732"))+R(1,32)+2/(49*R("2.645"))))/b
    M += R("2.122")*8/(18*b*R("2.5")**3)
    require(M < R("1.497"), "four-shell bound")
    margin = 1/(2*C)-R(".085")*R("1.497")
    require(margin > R(".00096"), "positive qualitative margin")
    print("PASS  30 short coefficients, scalar comparisons and margin >", margin)


def mixed(f,budget):
    X,Y = 1+t+d,1+t-d
    P,Q = 6-5*X,6-5*Y
    cost = budget+B(t+d)+B(t-d)
    H = z**5*(cost**2-f**2-P**2*X**5-Q**2*Y**5-P*Q*T(z**2-2-2*t,X*Y))
    H += f*(P*T(z**2+2*d,z**2*X)+Q*T(z**2-2*d,z**2*Y))
    return sp.Poly(H,t,z,d,domain=sp.QQ)


def cube(poly, tt, zz, sign):
    """Compose using d²=(1/5-|t|)² w. No triangle sampling."""
    def uv(expr):
        return sp.Poly(expr,u,v,domain=sp.QQ)
    T0,Z0,D2 = uv(tt),uv(zz),uv((a-sign*tt)**2)
    powers = [[x**i for i in range(n+1)] for x,n in
              [(T0,poly.degree(t)), (Z0,poly.degree(z)), (D2,4)]]
    parts = [uv(0) for _ in range(5)]
    for (i,j,k),coef in poly.terms():
        require(k%2 == 0 and k <= 8, "even short-side difference")
        parts[k//2] += powers[0][i]*powers[1][j]*coef
    coeff = {(i,j,r):num for r,part in enumerate(parts)
             for (i,j),num in (part*powers[2][r]).terms() if num}
    return sp.Poly.from_dict(coeff,(u,v,w),domain=sp.QQ)


def main():
    scalar_checks()
    knots = list(map(R,["1.095","1.31","1.84","1.96","2"]))
    pieces = (ramp(z),-R(".62"),R(31,3)*(z-R("1.9")),R(".62"))
    total = 0
    for idx,f in enumerate(pieces):
        lo,hi = knots[idx:idx+2]
        zz = lo+(hi-lo)*v
        poly = mixed(f,g(z) if idx == 0 else R("1.735"))
        for sign in (-1,1):
            tt = (zz-2)*u if idx and sign < 0 else sign*a*u
            H = cube(poly,tt,zz,sign)
            total += positive_bernstein(H,(17,17,4),f"piece_{idx}_" + ("plus" if sign > 0 else "minus"))
    H = cube(mixed(R(".62"),R("1.735")),a*u,2+a*u*v,1)
    total += positive_bernstein(H,(17,17,4),"piece_4_plus")
    require(total == 14580, "mixed coverage")
    print("PASS  9 polynomial pieces,", total, "strictly positive mixed coefficients")


if __name__ == "__main__":
    main()
