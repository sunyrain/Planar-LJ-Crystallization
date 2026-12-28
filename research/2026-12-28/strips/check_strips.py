"""Independent finite checks for the cyclic decomposition and window recursion.

Run python -I -B check_strips.py. This is a diagnostic on formal words, not
a classification of physical surfaces. Forced patches can have missing
nominal unit edges across an opening. No geometric realization is inferred.
"""
import sys
from pathlib import Path
from collections import Counter
from functools import lru_cache
sys.path.insert(0,str(Path(__file__).resolve().parent))
import verify_strips as V
if not __debug__: raise RuntimeError("enable assertions")

dxy=((2,0),(1,1),(-1,1),(-2,0),(-1,-1),(1,-1))
def move(p,c):
    a,b=dxy[int(c)]
    return p[0]+a,p[1]+b

def mir(s):
    return ''.join(str(-int(z)%6) for z in reversed(s))

def turn(c,b):
    return (int(b)-int(c)+1)%6-1

def legal(s):
    return all(turn(s[i-1],c)<=2 for i,c in enumerate(s))

def name(w):
    if len(w)==1:return w
    return 'a' if w[:2]=='54' else 'd'

def decode(w):
    c=name(w)
    if len(w)==1:return w
    z=w if c=='a' else mir(w)
    return ('5' if c=='a' else '1')*(z.count('5')+1-int(z.endswith('1')))

def words(P):
    # Enumerate block lists up to rotation. No quotient by reflection.
    alph=['0','1','5']
    for k in range(2,P+1):
        for w in ('54'+'5'*(k-2)+'0','54'+'5'*(k-1)+'1'):
            alph.extend([w,mir(w)])
    A=[]
    for w in alph:
        x=n=0
        for c in w:x,n=move((x,n),c)
        A.append((w,x,n,decode(w)))
    def brute(lst,x,n,top,core):
        if x==2*P:
            if n or not legal(top) or not legal(core):return
            if not any(len(w)>1 for w in lst):return
            if all(lst<=lst[j:]+lst[:j] for j in range(1,len(lst))):yield lst
            return
        for w,b,y,h in A:
            if lst and lst[0]>w:continue
            if b+x+abs(y+n)>2*P:continue
            if top and (turn(top[-1],w[0])>2 or turn(core[-1],h[0])>2):continue
            yield from brute(lst+(w,),x+b,n+y,top+w,core+h)
    return brute((),0,0,'','')


def runs(s):
    # Split at each horizontal. Return strict runs and count intervening zeros.
    assert '0' in s
    j=s.index('0')
    q=s[j+1:]+s[:j+1]
    r=[]
    for c in q:
        d=1 if c in '45' else -1 if c in '12' else 0
        if r and d==r[-1][0]:r[-1][1]+=c
        else:r.append([d,c])
    return r

def recognition(s):
    assert legal(s) and '3' not in s and '24' not in s+s
    s2=s*2
    # Enforce the three tests independently of block indexing.
    for d,t in runs(s):
        assert t.count('2')+t.count('4')<=1
    for i,c in enumerate(s):
        if c!='4':continue
        assert s[i-1]=='5'
        k=i+1
        while s2[k]=='5':k+=1
        j=k
        while s2[j]=='0':j+=1
        if j-k<2:
            while s2[j]=='1':j+=1
            assert s2[j]!='2'

def view(P,ws):
    period=2*P
    # Follow the two walks independently. The surface fan constructed below
    # supplies the incidences. A deleted vertex is read off the original walk.
    top=''.join(ws)
    old=set()
    p=(0,0)
    rays={}
    for h,c in enumerate(top):
        x,n=p
        key=x%period,n
        assert key not in old
        old.add(key)
        size=3-turn(top[h-1],c)
        rays[key]={(int(c)+i)%6 for i in range(size+1)}
        assert (int(top[h-1])+3)%6 in rays[key]
        p=move(p,c)
    assert p==(period,0)
    height=[]
    p=(0,0)
    for c in ''.join(map(decode,ws)):
        x,n=p
        assert x==len(height)
        height.append(n)
        if c=='0':height.append(n+1)
        p=move(p,c)
    assert p==(period,0)
    def core(x,n):
        return n>=height[x%period] and (n-x)%2==0
    deleted={}
    marks={}
    p=(0,0)
    for index,w in enumerate(ws):
        pts=[p]
        for c in w:
            p=move(p,c)
            pts.append(p)
        if len(w)==1:continue
        direction=1 if name(w)=='a' else -1
        if direction<0:pts.reverse()
        lift=[z for z in pts if not core(*z)]
        k=len(decode(w))
        u=len(lift)-k+1
        assert u in [0,1] and lift==pts[2:-1]
        marks[index]=(k,u,direction,lift)
        for i,(x,n) in enumerate(lift):
            key=x%period,n
            assert key in old and key not in deleted
            assert (x,n)==(lift[0][0]+direction*i,lift[0][1]-i)
            deleted[key]=(direction*(1+int(i==k-1)),index,i)
    assert {z for z in old if not core(*z)}==set(deleted)
    for (x,n),(a,j,i) in deleted.items():
        k,u,f,lift=marks[j]
        assert core(x+f,n+1) and not core(x-f,n+1)
        assert core(x+2*f,n)==(abs(a)==1)
        contact=set()
        for b in rays[x,n]:
            v,z=move((x,n),b)
            if core(v,z):continue
            t,l,h=deleted[v%period,z]
            assert j==l
            contact.add(h)
        assert contact=={h for h in (i-1,i+1) if 0<=h<len(lift)}
        assert len(rays[x,n])==len(contact)+3-abs(a)
    # Reverse undirected incidences along the top.
    for key,dirs in rays.items():
        for b in dirs:
            x,n=move(key,b)
            z=x%period,n
            assert core(*z) or z in deleted
            if z in rays:assert (b+3)%6 in rays[z]
    return height,deleted,marks

def lattice(P,rows,word):
    # All unit pairs are linked. Above the full half plane check the full
    # link of every site. Compare boundary links with the exhibited walk.
    period=2*P
    def kept(p):
        x,n=p
        if n<0:return False
        return (x+n)%2==0 and (n>=len(rows) or x%period in rows[n])
    p=(0,0)
    wanted={}
    for j,c in enumerate(word):
        assert kept(p)
        x,n=p
        key=x%period,n
        assert key not in wanted
        wanted[key]={(int(c)+i)%6 for i in range(4-turn(word[j-1],c))}
        p=move(p,c)
    assert p==(period,0)
    for n in range(len(rows)+2):
        for x in range(n%2,period,2):
            if not kept((x,n)):continue
            have={i for i in range(6) if kept(move((x,n),i))}
            assert have==wanted.get((x,n),set(range(6))),(word,x,n,have,wanted.get((x,n)))
    print("ideal lattice, period",P,"verified outer word",word)


def classify(ws,marks):
    cases={}
    for j,(k,u,f,lift) in marks.items():
        def read(x,dx):
            w=ws[(j+x*dx)%len(ws)]
            return name(w if dx>0 else mir(w))
        a=''.join(read(i,-f) for i in range(1,4))
        l=[idx for idx,p in enumerate(V.lefts,1) if all(c in ok for c,ok in zip(a,p))]
        assert len(l)==1
        right=read(1,f) in 'a5'
        assert not (right and u)
        cases[j]=(l[0],right)
    pair={}
    for j,(l,right) in cases.items():
        if l not in (2,5):continue
        f=marks[j][2]
        h=(j-3*f)%len(ws)
        assert h!=j and marks[h][2]==-f and cases[h][0]==7-l
        pair[j]=h
    assert all(pair[pair[j]]==j for j in pair)
    # Independent budget using the first heights of full runs.
    def gain(r):
        return sum((54000,199000,234000,247000)[min(i,3)] for i in range(r))
    core=''.join(map(decode,ws))
    pot=sum(gain(len(t)) for d,t in runs(core) if d)
    reserve=sum(gain(marks[j][0])+210000*(int(right)+(l==5)) for j,(l,right) in cases.items())
    assert reserve<=pot
    return cases

def direct(P,ws,stats):
    # Compare the prices from the full periodic geometry with the envelope
    # from independent left and right continuations. All translates within
    # the rectangular window are used, without identifying equal orbits.
    period=2*P
    height,deleted,marks=view(P,ws)
    cases=classify(ws,marks)
    for j,(k,u,f,lift) in marks.items():
        case,right=cases[j]
        stats[case]+=1
        left=V.lefts[case-1]
        right=V.rights[0 if right else 1]
        for i,(x,n) in enumerate(lift):
            src=V.source(abs(deleted[x%period,n][0]),min(i,3),case==1)
            bill=V.fees[1+int(len(lift)>1)] if src.corrected else V.fees[0]
            for a in range(-V.W,V.W+1):
                xx=x+f*a
                y=height[xx%period]-n
                for v in range(max(y,-V.N+(y+V.N)%2),V.N+1,2):
                    inside=(a,v)==(3,-1) and i+3<=k
                    bill+=src.price(a,v,0,inside)
            for (x0,n0),(t,index,h) in deleted.items():
                v=n0-n
                if abs(v)>V.N:continue
                for xx in range(x-V.W+(x0-x+V.W)%period,x+V.W+1,period):
                    a=f*(xx-x)
                    here=j==index and xx==lift[h][0]
                    if here and abs(i-h)<=1:continue
                    if j==index and i==h:stats['self']+=1
                    bill+=src.price(a,v,t*f,here)
            cap=src.cost(i,k-i,u,left,right)
            assert bill<=cap,(P,ws,j,i,bill,cap)
            stats['sites']+=1
            stats['tight']+=bill==cap
    stats['words']+=1

def run():
    lattice(3, [{0,2},{1,3},{2,4}], '01110544')
    lattice(3, [{0,2},{1,3},{0,2}], '01210554')
    lattice(4, [{0,2},{7,1,3},{2,4}], '0111005435')
    V.log=V.Ledger()
    V.forks=V.far_table()
    V.seam_bounds()
    V.D=V.collect()
    V.log.finish()
    V.fees=V.scalar_checks()
    total=Counter()
    for p in range(3,7):
        s=Counter()
        for ws in words(p):
            recognition(''.join(ws))
            direct(p,ws,s)
        print("period",p,"cyclic lists",s['words'],"sources",s['sites'],
              "repeated self images",s['self'],"tight windows",s['tight'])
        total.update(s)
    print("counts by left case",[total[c] for c in range(1,9)])
    assert total['words']==2260 and all(total[c] for c in range(1,9))
    assert total[2]==total[5] and total['self']>0
    print("PASS")
if __name__=="__main__":run()
