"""Part XXIV. Short boundary walks at horizontal period four."""
from fractions import Fraction as F
from itertools import product
from math import isqrt
from seam import coslo, w

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

a,b,U = F(".945"),F("1.083"),F(".13")
pi = F("3.1415")


def walks():
    assert min(w(a),w(b))>U and 2*a*a>F("1.31")**2
    assert 4-b > 2*b and (4-2*b)**2+F("1.31")**2 > 4*b*b
    # Three interior corners, or two adjacent interior corners.
    assert 3*104+74>360 and a*(1+2*coslo(76))>b
    # Any seven triangles among a fan with at least seven faces.
    assert 7*(F(".193")**2+F(".322")**2)*U < (pi/3)**2
    # Store steps as (twice the x coordinate, y in row spacings).
    S = ((2,0),(1,1),(-1,1),(-2,0),(-1,-1),(1,-1))
    words = [steps for steps in product(S,repeat=5)
             if tuple(map(sum,zip(*steps)))==(8,0)]
    assert len(words)==20
    sizes = []
    for v in words:
        assert v.count((2,0))==3 and v.count((1,1))==v.count((1,-1))==1
        sizes.append((v.index((1,-1))-v.index((1,1)))%5)
    assert [sizes.count(i) for i in range(1,5)]==[5]*4
    print("Five steps: 20 oriented words, five of each size 1 through 4.")


def vectors():
    R,d = F(".083"),F(".144")
    assert b**8*U/36 < R**2
    # Invoke the small branch of the local inverse from Section 339.
    for x in (d,F(".15")):
        assert F(".115")+F("1.37")*x*x < x
        assert F("1.10")*R+F("1.45")*x*x < x
    assert F("1.10")*R+F("1.45")*d*d < F(".122")
    assert F("1.37")*d*d < F(".029")
    t = F(".16")
    assert d/a < t-t**3/6 and 1 < F("1.01")*(1-t*t/6)
    f = F("1.01")/a
    c = F("1.30")**2+2*F(".82")**2
    assert F(".222")-f*F(".029")>0
    assert R*R*(c+(f*F("1.38"))**2) < (F(".222")-f*F(".029"))**2
    assert R**2+b*F(".222")**2 < F(".25")**2
    turn = F(".286")
    assert R*R*(3*F("1.30")**2+10*F(".82")**2) < turn**2
    assert 2*a*(1-turn*turn/8)>F("1.87")
    print("Apex contact error < .25 and two straight steps > 1.87.")


def nearby():
    h = F(".774")
    assert a*a-(b/2)**2 > h*h
    assert (1+(1-a*a))/(2*h) < F(".716")
    assert b/(4*h) < F(".35")
    loss = U*(4*(F(".716")/6)**2+(F(".70")*b**4/6)**2)
    assert F("1.732")**2 < 3 and loss < (F("1.732")-F("1.625"))**2
    z = F(".267")
    assert 4*(F(".28")**2+F(".24")**2)*U < z*z
    x = pi/3-z/2
    assert 2*a*(x-x**3/6+x**5/120-x**7/5040) > F("1.49")
    print("Two heights > 1.625 and exposed end distance > 1.49.")


def attraction(r):
    return F("2.122")/r**6


def distant():
    # i rows below the apex. The integer h is twice the horizontal offset.
    S = 10**6
    total,count = F(0),0
    for i in range(1,10):
        for h in range(-16,17):
            if (h-i)%2:
                continue
            D = h*h+3*i*i
            if not 16 < D <= 256:
                continue
            offset = min(abs(h-8*t) for t in range(-3,4))
            assert offset<=4
            steps = max(i,(offset+i)//2)
            R = F(isqrt(D*S*S),2*S)
            bound = R-F(".25")-(steps-1)*F(".144" if i==1 else ".122")
            assert bound>0
            total+=attraction(bound)
            count+=1
    # For i=1 one horizontal step suffices. In deeper rows use
    # a path of length at most 2R/sqrt(3).
    assert 4*F(".122")**2 < 3*F(".141")**2
    assert 8*F(".859")-F(".128") > F("6.74")
    assert 8-F(".25")-F(".144")>F("6.74")
    disk = F(".45")
    assert 2*disk < a
    tail = F("1.061")/(disk**2*(F("6.74")-disk)**4)
    assert total+tail < F(".178")
    print("Distant terms", count, "upper millionths", int(S*total)+1,
          "tail",int(S*tail)+1)


def deletion():
    assert attraction(F("1.625"))<F(".116")
    assert attraction(F("1.49"))<F(".194")
    assert attraction(F("1.87"))<F(".050")
    assert 2*F(".083")**2 < F(".12")**2
    assert attraction(F("1.87"))+attraction(F(2))+F(".00106")<F(".085")
    for k in (1,2,3):
        internal=(k-1)*F("1.005")+(k==3)*F(".085")
        external=2*k+(3*k-2)*F(".116")+2*F(".194")+2*k*F(".050")+k*F(".178")
        margin=k*F("3.38159")-internal-external
        assert margin>F(".015")
        print("Top size",k,"total upper",internal+external,
              "saving greater than",margin)
    assert F("6.756342")-F(".445")-F(".13") < F("6.182")
    assert F("6.756342")-2*F(".445") < F("5.867")


if __name__=="__main__":
    walks()
    vectors()
    nearby()
    distant()
    deletion()
