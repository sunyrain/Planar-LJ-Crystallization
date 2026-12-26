"""Exact scalar checks for Part XIV. Run with assertions enabled.

The geometry, comparison of the rank sums and reduction to these inequalities
are in the paper. Only integer and rational arithmetic is used.
"""
from fractions import Fraction as F
from math import isqrt
from metric import directions, tail, layers, L, U, b, mu, pi, A, G, J
from intrinsic import up

if not __debug__:
    raise RuntimeError("This certificate requires Python assertions.")

ds, H, H1 = F(".00477"), F(".25"), F(".33")


def report(name, *numbers):
    print(name, "upper millionths", [up(x, 10**6) for x in numbers])


def stress(R):
    # Section 144 with a signed first moment by layer. For s=3 use
    # the exact horizontal layer(s) hit by each of the three directions.
    B = [F(0)]*(2*R+1)
    err = moment = F(0)
    assert F(".00466")/(4*b*b) < F(".002")
    for j,k,s in directions(R):
        if not k:
            continue
        a = j*(j+k)
        r = F(isqrt(s*10**12),10**6)
        if a:
            w = layers(j,k)
            c = 12*L*(1-L/s**3)/s**4
            left = F(1)
            for i in range(k):
                left -= w[i]
                B[i] -= a*c*left
            err += 12*(U-L)*abs(a)*k/s**4
            moment += 12*(U-L)*abs(a)*k*(k-1)/(2*s**4)
        z = F("12.74")/s**3*k*(F("1.18")*k/s+(8/r+4/b)*abs(a)/s)
        moment += z*(G+k*A)
        if s==3:
            m = 16*F(".871")/s if k==1 else 8/r+F(".002")
            z = F("12.74")*k*m/s**4
        err += z*A
    base = F("12.74")/b
    fac = F("1.18")/(b*R)+F(8,R)+4/b
    err += base*(1+A*fac)*tail(R,5)
    moment += base*(tail(R,4)/(2*b)+fac*(G*tail(R,5)+A*tail(R,4)/b))
    err += sum(map(abs,B))
    moment += sum(i*abs(v) for i,v in enumerate(B))
    report("stress and first moment",err,moment)
    assert err < H and moment < H1


def lift():
    eps = F(".0335")
    lo, hi = F(".9831"), F("1.0167")
    assert lo**2 < 1-eps and hi**2 > 1+eps
    assert (1+2*F(3,4)**2)*F(4,3)+F(1,3)==F(19,6)
    c,d = F(".064"),F(".060")
    assert eps*(3+F(2,3)) < c*2*(1-eps)
    assert eps*(F(3,4)+F(8,3)) < d*2*(1-eps)
    assert (1-eps)*25 > (1+eps)*17
    assert 1-c*c > F(".997")**2
    assert (hi-lo)**2+hi**2*((c+d)**2+F(".003")**2) < F(".131")**2
    assert (1-F(19,6)*eps)/hi-2*F(".131")/3 > F(".79")
    print("quarter scales and extrapolation PASS")


def rectangles(R):
    right = left = n = m = F(0)
    for j,k,s in directions(R):
        if j>=0:
            w = max(1,j)
            right += F(w,s**3)
            n += F((w+1)*max(1,k),s**3)
        elif j<=-k:
            w = max(1,-j-k)
            left += F(w,s**3)
            m += F((w+1)*k,s**3)
        else:
            x,y = j+k,-j
            n += F(x*(2+y),2*s**3)
            m += F(y*(2+x),2*s**3)
    h = max(right,left)+(J+F(2,R))*tail(R,5)
    n += (J+F(3,R))*(J+F(1,R))*tail(R,4)
    report("blocked chords M,N,N'",h,n,m)
    assert h<F(".107") and n<F(".326") and m<F(".271")


def extent(j,k):
    return abs(j)+int(j==0 or j==-k)


def transport(R,u):
    h = n = F(0)
    for j,k,s in directions(R):
        w = [F(abs(t*t-s),3*s) for t in (2*j+k,j+2*k,k-j)]
        horizontal = sum(v*abs(j-d)/2 for v,d in zip(w,(1,0,-1)))
        change = F(".045")*k+F(".136")
        if k==1:
            r = F(isqrt(s*10**12),10**6)
            change = A*sum(w)*8/r
        if k==0:
            change = F(0)
        h += (horizontal+3*extent(j,k)*change)/s**3
        n += (k*u+ds)*(sum(w)+change)/s**3
    p = J+F(1,R)
    v = F(".045")*J+F(".136")/R
    h += p*(F(5,6)*tail(R,5)+3*v*tail(R,4))
    n += (J*u+ds/R)*(F(5,3)*tail(R,5)+v*tail(R,4))
    return F("25.48")*u*h,F("25.48")*n


def inventory(R):
    scale = 10**8
    assert R == 60 and 2*J*R*mu < 1
    assert (1+mu)**2*3 < F("1.76")**2
    assert 2*J+F(6,R) < F("2.42")
    assert (2*(1+mu)+pi*(1+mu)**2/R)/F(".433") < F("4.85")
    assert (4*mu)**2*F(4,3) < F(".033")**2
    data = []
    count = 0
    for j,k,s in directions(R):
        times = []
        leak = F(0)
        for d in (k,abs(j),abs(j+k)):
            if d <= 1:
                continue
            w = min(scale,isqrt((3*d*d*scale**2)//(4*s))+1+14*scale//1000)
            leak += 2*mu*(d-1)/d
            for i in range(1,d):
                left = -((-w*(1000*i+7))//(1000*d))
                right = -((-w*(1000*(d-i)+7))//(1000*d))
                times.append((F(i,d),left,right))
        count += len(times)
        total = prefix = 0
        for _,left,right in sorted(times):
            total += (2*prefix+left)*right
            prefix += left
        data.append((extent(j,k),max(k,1),s,F(total,scale**2),leak))
    print(len(data),"steps,",count,"crossings")
    return data


def check(mode, R, data):
    wide, full = mode=="wide", mode=="mesh"
    print(mode)
    if wide:
        delta,u,t,root = map(F,(".02",".0202",".0243",".04"))
        a,y0,jump,loss = F(".919"),F(".919"),F("5.94"),156
        C,K,g = F("1.62"),F("1.95"),F(".87")
        clip, good = F(".985"),F(".9655")
    else:
        delta,u,t,root = map(F,(".01",".01005",".0142",".0226"))
        a,y0,jump,loss = F(".953"),F(".615"),F("5.72"),130
        C,K,g = F("1.51"),F("1.84"),F(".868")
        clip, good = F(".95"),F(".79")
    lo,hi = 1-delta,1+delta
    s0 = u*u+2*t*t
    h0 = 4*t*ds+int(full)*s0
    assert hi**2-1==2*u and u+F(".00406")<t
    assert s0<root**2
    assert (1+mu)**2*a<1-F(10,3)*u
    assert (1+mu)**2*y0<good**2 and y0<=a
    assert (F("2.31")+2*mu*F("1.64"))**2 < jump*a
    assert 96*U < loss*a**5
    s,z = F("1.0041")**2,hi**2
    assert 1+2*F(".00406") < s
    def pot(w):
        return L*L/w**6-2*L/w**3
    deriv = 6*L*(1-L/s**3)/s**4
    assert 8*(pot(z)-pot(s)-deriv*(z-s))/(z-s)**2>70
    assert 1-(U-1)**2 > F(".996")
    # Angle gradient, radial error and horizontal projection.
    co = (2*hi**2-lo**2)/(2*lo**2)
    fac = hi**2/(2*lo**2)
    assert 1+2*fac**2 < C**2*lo**4*(1-co**2)
    assert 1/lo**2+hi**2*C*C < K*K
    assert F(3,4)+(K*root)**2<g*g
    assert 2/(1+lo)**2<F(".52") and 2/(1+lo)<F("1.011")
    cost = F(".503")*16*C**2+F(".51")*4*C**2+4*C*K+F("1.011")*2*C
    # Order of entries B, M, N, N'.
    h = H+H1
    rho = F(".00932")
    E = [cost*H,2*h0*cost*H+(g+rho)*H,
         int(full)*s0*cost*H+2*((g+rho)*h+A*H),0]
    D = [0,hi*H,2*hi*h,0]
    if full:
        E[2]+=delta*H
        D[2]+=(1+hi)*H
    else:
        for i in (1,2):
            E[i]+=4*delta*H
            D[i]+=4*hi*H
    trace = [2*((1+delta)*v+delta*w) for v,w in zip(E,D)]
    trace[0]+=2*F(".52")*H
    report("trace",*trace)
    lm,ln = transport(R,u)
    report("linear",lm,ln)
    # At nominal lengths x,y>=.98, v<=mu^2 and |m|<=mu.
    assert F(".98")*(1+mu)**2<1 and 1-(1+mu)**(-2)<=2*mu
    assert (130+12*U/F(".98")**4)*mu**2 < F(".008")
    fee = F(".008")+F("25.48")*F("1.76")*u+4*U*(clip**(-6)-1)
    fee = F(0) if full else fee
    report("blocked coefficient",fee)

    def slope(y):
        return 4*U*(1/(a*y**3)+1/(a*a*y*y)+1/(a**3*y))
    v0 = jump*F("2.42")*F("4.85")*slope(y0)/2
    xs = J*tail(R,3)+tail(R,4)
    ys = J*tail(R,4)+tail(R,5)
    vb = v0*tail(R,4)
    vm = v0*h0*xs
    vn = v0*s0*J*tail(R,3)
    mb = F(".188")/3+F("4.85")*tail(R,5)
    mm = F("4.85")*h0*ys
    mn = F("4.85")*s0*J*tail(R,4)
    for extent0,k,s,z,leak in data:
        y = max(y0,a-6*jump*t**2*z)
        v = F(up(2*jump*z*slope(y)/s**3,10**12),10**12)
        vb += v
        vm += v*h0*extent0
        vn += v*s0*k
        f = F(".033")+leak
        mb += f/s**3
        q = 2*root*F(5,3) if full else 4*root
        mm += (f*h0+q*(ds+int(full)*t))*extent0/s**3
        mn += (f*s0+q*t)*k/s**3
    if not full:
        vn,mn = vm,mm
    report("variance",vb,vm,vn)
    report("mean",loss*mb,loss*mm,loss*mn)
    unit = F(".9838") if full else F(".996")
    result = [70-trace[0]-vb-loss*mb,
              unit-F(".02")-trace[1]-lm-vm-loss*mm-F(".107")*fee,
              2*unit-F(".04")-trace[2]-ln-vn-loss*mn-F(".326")*fee,
              2*unit-F(".271")*fee]
    print("remaining lower millionths",[-up(-v,10**6) for v in result])
    # Outward rounding of the four separate losses in the paper.
    items = [trace[:3],(lm,ln),(vb,vm,vn),(loss*mb,loss*mm,loss*mn),(fee,)]
    bounds = {
        "mesh": ("19.031 .478 2.110",".076 .156","26.606 .142 .090","9.216 .061 .043","0"),
        "narrow": ("19.031 .499 2.126",".076 .156","26.606 .050 .050","9.216 .019 .019","1.989"),
        "wide": ("21.878 .561 2.216",".153 .276","29.161 .059 .059","11.060 .039 .039","1.317")
    }
    for group,limits in zip(items,bounds[mode]):
        assert all(x<=F(y) for x,y in zip(group,limits.split()))
    B,M,N,O = result
    bmin,mmin,nmin = {
        "mesh": (14,".20",".74"),
        "narrow": (14,".12",".20"),
        "wide": (7,".024",".28")
    }[mode]
    assert B>=bmin and M>=F(mmin) and O>=F(nmin) and N+O>=2*F(nmin)
    print("budget PASS")




def finite_range():
    # Universal constants for both occupied-label tests.
    R = 4096
    w = F(1,R)
    c = F(".9655")
    assert F(".919")*(1+mu)**2 < c*c < 1-F(5,3)*F(".0404")
    assert 2*b > F("1.72")+2*w and 3*b > F("2.5")+2*w
    assert F("2.5")*c > 2 and 2+2*F(".65") < 2*F("1.72")*c
    assert 2/(F(".65")-A*w)**2*2 < 10
    assert F("3.44")*J+3*w < 4
    assert (20+w)**2 < 450 and (4/F(".855")+w)**2 < 23
    assert 23*2*U < 50 and (2*F("3.44")+w)**2/2 < 24
    assert F(".0058")**2>2*F(".00406")**2
    assert F(".0058")+2*F(".00466")**2 < F(".006")
    assert 1-c-F(".006") > F(1,40)
    assert 12*U/c < 14
    # Projection bounds with H=7R and H1 < 49R^2/2.
    C,K = F("1.62"),F("1.95")
    cost = F(".503")*16*C**2+F(".51")*4*C**2+4*C*K+F("1.011")*2*C
    assert cost<43 and 4*F(".0243")*ds<F(".001")
    rho = F(".87")+F(".00932")+F("1.02")
    assert 7*43<320 and 49+14*w<50
    assert 7*43*F(".002")+rho*7+4*F("1.04")*7<60
    assert (rho*50+w*(7*43*F(".002")+2*A*7+4*F("1.04")*7))<110
    assert F("1.011")**2<F("1.023")
    assert 2*K**2<8 and 4*F("1.0041")**2<F("4.04")
    assert (F("1.02")+F("1.0041"))**2<F("4.1")
    # Normalize B and M by R, N by R^2.
    for th,err,rad,neg,fe,ff,both in [
            (320,w,F("1.023")*w,0,670,1320,3400),
            (60,F(".001")*w,0,0,125,250,630),
            (110,0,0,F("4.1")*14*w,225,450,1130)]:
        assert F("2.04")*th+rad<=fe
        assert F("4.04")*th+8*err+neg<=ff
        assert 10*w+fe+2*ff<both
    # Shell contributions, then sum the dyadic series.
    q = 450*50*F(4,3)*w**2
    cost_b = (500*1320+336*3400)*F(8,7)*w**3
    cost_m = q+(500*250+336*630)*F(8,7)*w**3
    cost_n = q+(500*450+336*1130)*F(4,3)*w**2
    report("distant deficits B,M,N,N'",cost_b,cost_m,cost_n,q)
    assert cost_b<F(".001") and cost_m<F(".002")
    assert cost_n<F(".050") and q<F(".002")
    print("finite physical radius",R,"PASS")


def strip_examples():
    # Finite tests only. In the (e,f) coordinates take period (q,K).
    # Use three arbitrary rows in q consecutive f columns.
    count = nonzero = blocked = 0
    for q in range(1,5):
        for K in (-2,0,2,4):
            if q+K<=0:
                continue
            P = q+K//2
            always = 1 << (3*q)
            def bit(j,k):
                u,j = divmod(j,q)
                k -= K*u
                return 0 if k<0 else (always if k>=3 else 1 << (k*q+j))

            # Each test asks whether all the labels in a fixed list
            # are occupied. A zero condition is encoded as impossible.
            def required(j,k,word):
                total = 0
                for h,l in word:
                    v = bit(j+h,k+l)
                    if v==0:
                        return 2*always
                    total |= v
                return total

            steps = [(1,0,1),(0,1,1),(-1,1,1)]+list(directions(3))
            tasks = []
            for j,k,s in steps:
                form = []
                if s>1:
                    if j>=0:
                        w,l = max(1,j),max(1,k)
                        box = [(x,y) for x in range(w+1) for y in range(l+1)]
                        form = [2*w,0,2*(w+1)*l,0]
                    elif j<=-k:
                        w = max(1,-j-k)
                        box = [(-x-y,y) for x in range(w+1) for y in range(k+1)]
                        form = [0,2*w,0,2*(w+1)*k]
                    else:
                        w,l = j+k,-j
                        box = [(-y,x+y) for x in range(w+1) for y in range(l+1)]
                        form = [0,0,w*(2+l),l*(2+w)]
                    assert (j,k) in box
                lost,miss = [],[]
                for x in range(q):
                    for y in range(32):
                        first = bit(x,y)
                        for sign in (1,-1):
                            last = bit(x+sign*j,y+sign*k)
                            if last!=always:
                                assert y<31
                                lost.append((sign,first,last))
                        if form:
                            req = required(x,y,box)
                            if req!=always:
                                assert y<31
                                miss.append((first,req))
                tasks.append((q*k-j*K,lost,miss,form))
            cutoff = []
            fan = [(0,0),(1,0),(2,0),(0,1),(1,1)]
            for i in range(6):
                word = [(0,-t) for t in range(i+1)]+fan
                pairs = [(required(x,y,word),required(x+1,y,word))
                         for x in range(q) for y in range(25)]
                assert pairs[-1]==(always,always)
                cutoff.append([(a,b) for a,b in pairs if a!=b])
            for mask in range(always,2*always):
                counts = []
                for flux,lost,miss,form in tasks:
                    D = C = 0
                    for sign,a,b0 in lost:
                        if mask & a and not mask & b0:
                            if sign==1:
                                D += 1
                            else:
                                C += 1
                    assert C-D==flux
                    if not form:
                        counts.append((D,C))
                    else:
                        failed = sum(1 for a,z in miss if mask & a and mask & z != z)
                        assert 2*failed<=sum(x*y for x,y in zip(form,(de,ce,n,m)))
                        blocked += failed
                    if len(counts)==3 and not form:
                        (de,ce),(n,_),(m,_) = counts
                assert de+ce>=abs(K) and q==P-K//2
                for i,pairs in enumerate(cutoff):
                    variation = sum((mask & a == a)!=(mask & z == z) for a,z in pairs)
                    assert variation<=de+ce+2*(i+1)*n
                nonzero += K!=0
                count += 1
    print("finite examples PASS",count,"strips,",nonzero,
          "tilted,",blocked,"blocked steps")


if __name__=="__main__":
    strip_examples()
    finite_range()
    stress(16)
    lift()
    rectangles(60)
    data = inventory(60)
    for mode in ("mesh","narrow","wide"):
        check(mode,60,data)
