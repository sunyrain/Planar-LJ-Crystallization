"""Integer certificate for Boundary chords in the planar Lennard-Jones surface problem.
Read both potential lists from the directory of this script.
Standard library, Python 3.10 or newer, run with assertions enabled.
"""
from fractions import Fraction as Q
from pathlib import Path

if not __debug__:
    raise RuntimeError("assertions are required")

S = 10**10
T = 10**12
A = Q("1.061")
low = Q("1.060911")
here = Path(__file__).resolve().parent
steps = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]


def up(q):
    return -((-q.numerator) // q.denominator)


def algebra():
    assert 2*low**2 > Q("2.25")
    assert Q(".008")+Q("25.48")*Q(5,3)*Q(".0202") < Q(".866")
    assert 4*low-2*A**2/27-Q(".866") > Q("3.134")
    # The four triangle angles leave at least 109.12 degrees.
    x = Q("35.44")*Q(22,7)/180
    assert Q("1.96")*(1-x*x/2+x**4/24-x**6/720) > Q("1.59")
    x = Q("4.13")*Q(22,7)/180
    assert Q("1.96")*(1-x*x/2) > Q("1.954")
    m = Q(".9657")
    assert m*m < 1-Q(5,3)*Q(".0404")
    assert m*m*3/4 > Q(".836")**2
    assert Q(".855")**2-Q(".51")**2 > Q(".686")**2
    for c in (Q(".84"), Q(".90")):
        z = (1-c/m)*Q(".836")
        assert (Q("1.02")**2-c*c)/4 < 2*Q(".686")*z + z*z
    # Stress on finite or infinite chains
    H, L, C, K, u, b = map(Q, (".247",".321","1.62","1.95",".02","1.02"))
    h0 = 4*Q(".0243")*Q(".00477")
    f = []
    for z,G in [(Q(0),Q(".87")),(Q(".70"), Q(".506"))]:
        R = (9*C**2*(Q(".503")*(1-z)+Q(".935")*z)
             + Q(".51")*4*C**2+(1+z)*(3*C*K+Q("1.011")*2*C))
        f.append([H*R,
                  H*R*2*h0+(G+Q(".00932"))*H+Q(3,2)*u*H,
                  H*R*2*h0+(G+Q(".00932"))*2*(H+L)+2*Q(".00548")*H+4*u*H])
    J = [Q(0), (b+u/2)*H, b*2*(H+L)+4*b*H]
    g = [2*(v+Q(".062")*(w+t)) for w,v,t in zip(*f,J)]
    g[0] += 2*Q(".52")*H
    assert all(a<b for a,b in zip(g,map(Q, ("23.928",".351","1.633"))))
    assert Q(".049")*Q(".00477")/Q(".00406") < Q(".058")
    tot = [70000-23928-12624-24585,
           996-20-153-351-16-58, 1992-40-276-1633-16-58, 1992]
    assert tot == [8863,398,-31,1992]
    assert [x-24 for x in tot[1:]] == [374,-55,1968]
    sk = 2*u*H*(Q(3,2)+Q(".062")*2)
    phi_lo = sum(2*low/j**5-A**2/j**11 for j in range(2,61))
    phi_up = sum(2*Q("1.060912")/j**5-low**2/j**11 for j in range(2,61))
    phi_up += 2*A/(4*60**4)
    assert Q(".0938") < sk+phi_lo < sk+phi_up < Q(".0942")
    print("combined tilt enclosure per million", int((sk+phi_lo)*10**6),up((sk+phi_up)*10**6))
    # Exceptional edges: two harmonic errors and the ordinary projection.
    def extra(G):
        return 3*H*(2*G+2*Q(".00466")+2*u)
    loss = extra(Q(".506"))+Q(".062")*(extra(Q(".87"))+8*H*b)
    assert loss < Q(".994")
    for c,p in [(Q(".90"),Q("2.13")), (Q(".84"),Q("3.14"))]:
        assert Q(".994")+Q(".246")*(Q(".866")+4*A*(c**(-6)-1)) < p
    assert (Q("1.155")+Q(3,60))*(Q("1.155")+Q(1,60)) < Q("1.5")
    print("stress ceilings per million", *(up(x*10**6) for x in g))
    print("available in doubled units per thousand", *tot)


def tail(p):
    return Q(22,7)*Q(61,60)**p/(Q(".866")*(p-2)*59**(p-2))


def box(j,k):
    # Rectangle directions, sizes and tree costs in (M,N,N').
    if j >= 0:
        w,l = max(j,1),max(k,1)
        count = (Q(w,2),(w+1)*l-1,0) if k else (Q(w-1,2),w+1,0)
        return (1,0),(0,1),w,l,count
    if j <= -k:
        w,l = max(1,-j-k),k
        return (-1,0),(-1,1),w,l,(Q(w,2),0,(w+1)*k-1)
    w,l = j+k,-j
    return (0,1),(-1,1),w,l,(0,Q(w*(l+2)-1,2),Q(l*(w+2)-1,2))


def inventory():
    assert Q("1.155")**2 > Q(4,3)
    assert Q("1.155")+Q(2,60) < Q("1.19")
    assert (Q("1.155")+Q(3,60))*(Q("1.155")+Q(1,60)) < Q("1.431")
    m = up(T*Q("1.19")*tail(5))
    total = [m,m,up(T*Q("1.431")*tail(4)),0]
    small = []
    n = 0
    inc = [up(T*Q('1.5')*tail(4))]*3
    for j in range(-70,71):
        for k in range(71):
            r = j*j+j*k+k*k
            if (not k and j <= 0) or not 1 < r <= 3600:
                continue
            n += 1
            a,b,w,l,count = box(j,k)
            for i,axis in enumerate(steps[:3]):
                opp = tuple(-z for z in axis)
                mult = w*l+l*(a in (axis,opp))+w*(b in (axis,opp))
                inc[i] += up(T*Q(mult,r**3))
            dx = max(0,-w*a[0])+max(0,-l*b[0])
            if abs(w*a[0])+abs(l*b[0])>3 or w*a[1]+l*b[1]>3:
                m0,p0,t0 = count
                m1,m2 = (2*m0,0) if j>=0 else (0,2*m0)
                total = [x+up(T*Q(y,r**3)) for x,y in zip(total,(m1,m2,p0,t0))]
                continue
            def bit(i,t):
                assert 0<=i+dx<=3 and 0<=t<=3
                return 1 << (i+dx+4*t)
            area = sum(bit(i*a[0]+h*b[0],i*a[1]+h*b[1])
                       for i in range(w+1) for h in range(l+1))
            x,y = bit(0,0),bit(j,k)
            assert area & x and area & y
            bridge = 0
            if r in (3,4):
                bridge = sum(bit(u,v) for u,v in steps if (j-u,k-v) in steps)
                assert bridge.bit_count() == 5-r and area & bridge == bridge
            small.append((r,area,x,y,bridge))
    print("edge charges per trillion", *inc)
    assert max(inc)<Q(".492")*T
    print("steps, local steps", n,len(small))
    print("remote coefficients per trillion", *total)
    assert n==6525 and len(small)==20
    caps = (Q(".00361"),Q(".00761"),Q(".02389"),Q(".03732"))
    assert all(a < b*T for a,b in zip(total,caps))
    return small,(Q('.00561'),*caps[2:])


def fan_ok(s):
    for z in (5,6,9,10):
        if s & (1<<z):
            e = [(s>>(z+x+4*y))&1 for x,y in steps]
            if sum(e)<2 or sum(x>y for x,y in zip(e,e[1:]+e[:1]))>1:
                return False
    return True


def flags(s):
    a,b,c = s&1, (s>>1)&1, (s>>4)&1
    return abs(a-b), a*(1-c), b*(1-c)


def shrink(s):
    return sum(((s>>(4*i))&7)<<(3*i) for i in range(4))


def read_table(name):
    lines = (here/name).read_text(encoding="ascii").splitlines()
    q = int(lines[0])
    assert q>=0
    H,V = [0]*4096,[0]*4096
    seen = set()
    for line in lines[1:]:
        a,b = map(int,line.split())
        assert a not in seen and 0<=a<8189 and b
        seen.add(a)
        if a<4095:
            H[a+1] = b
        else:
            V[a-4094] = b
    assert H[0]==H[-1]==V[0]==V[-1]==0
    print(name, "flux multiplier", q, "entries", len(seen))
    return H,V,q


def check(c,small,caps,local_fan):
    H,V,q = read_table("connected.tsv" if local_fan else "general.tsv")
    h = Q(".866")+4*A*(c**(-6)-1)
    x0,y0,z0 = (up(S*(t*h-s)) for t,s in zip(caps,map(Q,(".374","-.055","1.968"))))
    shift = Q(".094")-Q(".002")*h
    pos,neg = up(S*shift),up(-S*shift)
    print("local flux coefficients",x0,y0,z0,pos,neg)
    data = []
    for r,area,x,y,bridge in small:
        def cost(t):
            return up(S*(Q(".866")/r**3 + 4*A*(t**-3-Q(1,r**3))
                         - Q("2.25")*(t**-6-Q(1,r**6))))
        value = adj = cost(r*c*c)
        if local_fan and bridge:
            adj = cost(Q("1.59")**2 if r==3 else Q("1.954")**2)
        credit = up(-S*Q("3.134")/r**3)
        data.append((area,x,y,bridge,value,adj,credit))
    lo = None
    counts = [0,0,0]
    for s in range(65536):
        if local_fan and not fan_ok(s):
            continue
        m,n,r = flags(s)
        left = x0*m+y0*n+z0*r+m*(pos if s&1 else neg)
        for area,x,y,bridge,value,adj,credit in data:
            if not s&x:
                continue
            if not s&y:
                left += credit
            elif s&area != area:
                left += adj if s&bridge else value
        right = H[shrink(s)]-H[shrink(s>>1)]+V[s&4095]-V[s>>4]+q*(n-r)
        gap = right-left
        assert gap>=0, (s,gap,bin(s))
        counts[0] += 1
        counts[1] += gap==0
        counts[2] += gap>0
        if gap>0 and (lo is None or gap<lo):
            lo = gap
    print("checked, equal, strict", *counts, "smallest positive slack", lo)


if __name__ == "__main__":
    algebra()
    small,caps = inventory()
    check(Q(".90"),small,caps,False)
    check(Q(".84"),small,caps,True)
    print("PASS")
