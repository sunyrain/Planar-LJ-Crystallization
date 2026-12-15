"""Optional search for an arc certificate. Only generated Lean data enter the proof.
SciPy and NumPy are needed only to search, never to check the Lean certificate.
The post-processing verifier uses Python integer arithmetic exclusively.
"""
from pathlib import Path
import math, json, sys
R = Q = 100000
S = 10**11

def search():
    import numpy as np
    import arcLP2 as m
    m.A = 107/40
    t = np.round(m.base_t(.85),5)
    r = np.round(m.base_r(.55),5)
    Z = m.lp(t,r,4,16,com=4e-8)
    circles = []
    for radius,p in zip(t,Z.T):
        if p[0] > 1e-10:
            a,b,c,d = (int(round(x*S)) for x in p)
            circles.append([int(round(radius*R)),a+8,b,c,d])
    return circles,[int(round(x*R)) for x in r]

def bern(p,D,x,y,z):
    a,b,c,d = p
    return (3*D**3*(a-c) + D**2*(b-3*d)*(x+y+z) +
            2*D*c*(x*y+y*z+z*x) + 12*d*x*y*z)

def check(p,D,l,h,n):
    if n:
        check(p,2*D,2*l,l+h,n-1)
        check(p,2*D,l+h,2*h,n-1)
        return
    for j in range(4):
        assert bern(p,D,*([l]*(3-j)+[h]*j))>=0,(p,D,l,h,j)

def width(r,t):
    n = (R//2)**2-(r-t)**2
    d = (r+t)**2-(R//2)**2
    return math.isqrt(max(0,n*Q*Q//d))

def lower(p,q):
    a,b,c,d = p
    s = 2*q*Q
    u = Q*Q-q*q
    den = Q*Q+q*q
    if q == 0: return (0,0,0,0)
    assert 0<q<=Q
    return (a*2*q*(3*Q**2-q**2)//(3*Q**3)-3,b*s//den,c*s*u//den**2,
            d*s*(4*u**2-den**2)//(3*den**3))

def row(circles,l,h):
    terms,qs = [],[]
    for t,*p in circles:
        q = min(width(l,t),width(h,t))
        terms.append(lower(p,q))
        qs.append(q)
    while qs and qs[-1]==0: qs.pop()
    return tuple(map(sum,zip(*terms))),qs

def residual(p,l,r):
    a,b,c,d=p
    k=25*40*l**12*(13*r-12*l)
    return (k*a+S*(25*107*r*R**12-50*40*r**7*R**6),
            k*b+S*(18*107*R**13-18*40*r**6*R**7),k*c,k*d)

def render(circles,r):
    for t,*p in circles:
        assert t>0 and p[0]>=0
        check(p,1,-1,1,4)
    center,qs = row(circles,R,R)
    bill = 3141593*sum(a[1] for a in circles)-10**6*sum(center)
    print('rings',len(circles),'bands',len(r)-1,'bill',bill,'/',10**6*S,bill/(10**6*S))
    assert 50*bill<=157*10**6*S
    assert r[0]==R and r[-1]==11*R
    bands=[]
    for l,h in zip(r,r[1:]):
        assert l<h
        p,q=row(circles,l,h)
        for z in (l,h):
            check(residual(p,l,z),2*R,-2*R,min(h,2*R),2)
        bands.append((h,q))
    def nums(q):
        return '['+','.join(map(str,q))+']'
    s='import ArcKernel\n\n/- Candidate witnesses. The kernel checks every integer inequality. -/\n'
    s+='namespace PlanarLJ.RealCheck\n\n'
    s+='def circleData : List RingData := [\n  '+',\n  '.join(
        '⟨'+str(t)+',⟨'+','.join(map(str,p))+'⟩⟩' for t,*p in circles)+']\n\n'
    s+='def fixedWidths : List Nat := '+nums(qs)+'\n\n'
    s+='set_option maxHeartbeats 50000000\nset_option maxRecDepth 4000\n\n'
    names=[]
    for k in range(0,len(bands),20):
        name = 'group'+str(k//20)
        part = bands[k:k+20]
        names.append(name)
        s+='private def '+name+' : List (Int × List Nat) := [\n  '+',\n  '.join(
            '('+str(h)+','+nums(q)+')' for h,q in part)+']\n'
        s+=f'private theorem pass_{name} : bandsOK circleData {r[k]} {part[-1][0]} {name} = true := by decide +kernel\n\n'
    s+='def bandData := '+' ++ ('.join(names)+')'*(len(names)-1)+'\n\n'
    s+='theorem verified_arcs : arcCheck circleData fixedWidths bandData = true := by\n'
    s+='  rw [arcCheck,Bool.and_eq_true]\n  refine ⟨by decide +kernel,?_⟩\n  unfold bandData\n'
    for name in names[:-1]:
        s+=f'  refine join_bands pass_{name} ?_\n'
    s+=f'  exact pass_{names[-1]}\n'
    return s+'\nend PlanarLJ.RealCheck\n'

if __name__ == '__main__':
    if not __debug__: raise SystemExit('Do not use -O')
    if '--search' in sys.argv:
        circles,r=search()
    else:
        circles,r=json.loads(Path('rings.json').read_text('utf8'))
    s=render(circles,r)
    if '--write' in sys.argv:
        Path('rings.json').write_bytes((json.dumps([circles,r],separators=(',',':'))+'\n').encode())
        Path('ArcWitness.lean').write_bytes(s.encode())
    else:
        assert Path('ArcWitness.lean').read_text('utf8')==s
        print('All exact integer checks passed. Witness source identical.')
