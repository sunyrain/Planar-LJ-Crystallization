"""Independent finite cross-checks on the table from verify_ears.py."""
from pathlib import Path
import re
from collections import defaultdict
W={}
for line in Path('verify_ears.log').read_text('ascii').splitlines():
    if not line.startswith('point'):continue
    x,n,s,r,p,v=map(int,re.findall(r'-?\d+',line))
    assert (x+n)%2==0 and s in (0,1,-1)
    # Test exact charges on a separate floating grid. Only diagnostic.
    for j in range(1001):
        d=r*1e-6+(3.5-r*1e-6)*j/1000
        a=1.06091162
        z=a/d**6
        exact=(.5 if s else 1)*z*(2-z)+.28*12*z*(1-z)/d*min(1,p*1e-6/d)
        assert exact <= v*1e-6+1e-13, (x,n,s,j,exact,v)
    assert (x,n,s) not in W
    W[x,n,s]=v
assert len(W)==115
for (x,n,s),v in W.items():
    if s: assert W[-s*x,-n,s]==v
cols=defaultdict(list)
for (x,n,s),v in W.items():
    if not s:cols[x].append((n,v))
def column(x,n):
    return sum(v for y,v in cols[x] if y>=n)

def all_halves(dir):
    # Expand *unmarked* single steps only, then choose a
    # maximum-weight matching among the equal consecutive slopes.
    count=0
    best=(-1,None)
    L=max(dir*x for x,y,s in W)+2
    def visit(x,n,prev,travel,core,prevmax,currmax):
        nonlocal count,best
        if dir*x>L:
            count+=1
            best=max(best,(core+currmax,travel))
            return
        # Travel in actual, unreversed headings at the left end too.
        for letter in (0,1,5):
            pair=(prev,letter) if dir>0 else (letter,prev)
            if pair==(1,5):continue
            y=x+dir*(1 if letter else 2)
            t=n+dir*({0:0,1:1,5:-1}[letter])
            k=column(y,t)+(column(x+dir,t+1) if not letter else 0)
            val=0
            if travel and pair in [(1,1),(5,5)]:
                # Coordinates relative to the *middle joint*.
                sig=1 if letter==5 else -1
                val=W.get((x-sig,n-1,sig),0)
            visit(y,t,letter,travel+str(letter),core+k,currmax,max(currmax,prevmax+val))
    if dir==-1: visit(0,2,5,"",0,0,0)
    else:visit(2,0,5,"",0,0,0)
    print("direction",dir,"unmarked words",count,"optimum",best)
    return best[0]
A=all_halves(-1)
B=all_halves(1)
C=sum(column(i,2-i) for i in range(3))
assert (A,B,C)==(224682,654041,145414)
print("core columns",C,"total",A+B+C)
print("PASS")
