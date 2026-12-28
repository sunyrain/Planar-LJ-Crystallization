"""Independent tests of the finite layer geometry and covariance factors.
Use python -I -B check_layers.py. No other files or packages are needed.
"""
from math import comb, gcd
from fractions import Fraction
from collections import Counter

if not __debug__:
    raise RuntimeError("enable assertions")

# Vertices (j,l) have rotated position (j+l/2,-sqrt(3)*l/2).
directions=((1,0),(1,-1),(0,-1),(-1,0),(-1,1),(0,1))
def add(p,d):
    x,y=directions[d%6]
    return p[0]+x,p[1]+y

def bond(p,q):
    return tuple(sorted((p,q)))

def intervals(row):
    for j in sorted(row):
        if j-1 in row:continue
        b=j
        while b+1 in row:b+=1
        yield j,b

def test(rows):
    m=len(rows[0])
    path=[(j,0) for j in range(m)]
    vertices=set(path)
    incidence=Counter()
    number=0
    for l,row in enumerate(rows[1:],1):
        for a,b in intervals(row):
            number+=1
            left=path.index((a,l-1))
            right=path.index((b+1,l-1))
            assert path[left:right+1]==[(j,l-1) for j in range(a,b+2)]
            new=[(j,l) for j in range(a,b+1)]
            path[left+1:right]=new
            vertices.update(new)
            for j in range(a,b+1):
                faces=[((j,l),(j,l-1),(j+1,l-1))]
                if j<b:faces.append(((j,l),(j+1,l),(j+1,l-1)))
                for p,q,r in faces:
                    incidence.update([bond(p,q),bond(q,r),bond(r,p)])
    assert len(set(path))==len(path)==m+number
    before={bond((i,0),(i+1,0)) for i in range(m-1)}
    after={bond(p,q) for p,q in zip(path,path[1:])}
    actual={bond(p,add(p,i)) for p in vertices for i in range(6)
            if add(p,i) in vertices}
    assert set(incidence)|before==actual
    assert len(actual-before)==3*(len(vertices)-m)-number
    assert all(incidence[b]==2-int(b in after)-int(b in before) for b in actual)
    headings=[]
    for p,q in zip(path,path[1:]):
        headings.append(directions.index((q[0]-p[0],q[1]-p[1])))
    assert set(headings)<={5,0,1} and 15 not in [10*i+j for i,j in zip(headings,headings[1:])]
    assert headings.count(5)==headings.count(1)==number
    # Independently trace the top edge in each doubled horizontal column.
    level={}
    for j,l in vertices:
        level[2*j+l]=max(l,level.get(2*j+l,-1))
    trace=[(0,0)]
    while trace[-1]!=(m-1,0):
        j,l=trace[-1]
        x=2*j+l
        if level.get(x+1,-1)>l:
            trace.append((j,l+1))
        elif (j+1,l) in vertices:
            trace.append((j+1,l))
        else:
            trace.append((j+1,l-1))
    assert trace==path
    return len(vertices)-m,number

def stacks(rows):
    yield test(rows)
    possible=[j for j in sorted(rows[-1]) if j+1 in rows[-1]]
    for mask in range(1,2**len(possible)):
        row={v for i,v in enumerate(possible) if (mask>>i)&1}
        yield from stacks(rows+[row])

def geometry():
    total=0
    for m in range(1,11):
        count=area=cuts=0
        for n,k in stacks([set(range(m))]):
            count+=1
            area+=n
            cuts+=k
        assert count==comb(2*m,m)//(m+1)
        print("base sites, stacks, area, intervals",m,count,area,cuts)
        total+=count
    print("geometry tests",total)
    for H in [1,2,4,8,16,32,64,128]:
        K=400*(H+1)
        a=200*(H+1)
        assert all(160*(l+1)<=a-l and a+H-2*l<=K-160*(l+1)
                   for l in range(1,H+1))
        n,k=test([set(range(H+1-l)) for l in range(H+1)])
        assert n==H*(H+1)//2 and k==H
    print("eight triangular stacks through height",H)

def covariance():
    steps=crossings=0
    for k in range(94):
        for i in range(-93,94):
            t=i*i-i*k+k*k
            if t<=1 or t>80**2 or (not k and i<0):continue
            events=sorted((Fraction(j,d),j,d-j)
                          for d in (k,abs(i-k),abs(i)) for j in range(1,d))
            z=prefix=0
            for _,left,right in events:
                z+=right*(left+2*prefix)
                prefix+=left
            assert 12*z==4*t*t-10*t+6*gcd(i,k)**2
            steps+=1
            crossings+=len(events)
    print("direct covariance, directions, crossing events",steps,crossings)
    assert steps==11613

if __name__=="__main__":
    geometry()
    covariance()
    print("PASS")
