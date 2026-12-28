"""Independent finite checks for the cyclic decomposition and window recursion.

Run python -I -B check_peaks.py. This is a diagnostic on formal words, not
a classification of physical surfaces. Forced patches can have missing
nominal unit edges across an opening. No geometric realization is inferred.
"""
import sys
from pathlib import Path
from collections import Counter
from functools import lru_cache
sys.path.insert(0,str(Path(__file__).resolve().parent))
import verify_peaks as V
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

def shared(w):
    return '4' in w and '2' in w

def rise(w):
    return w.count('5')-int('0' not in w)

def name(w):
    if shared(w):
        return 'o' if rise(w)==1 else 'a'
    if len(w)==1:return w
    return 'a' if w[:2]=='54' else 'd'

def decode(w):
    c=name(w)
    if len(w)==1:return w
    if shared(w):
        return '5'*rise(w)+'1'*rise(mir(w))
    z=w if c=='a' else mir(w)
    return ('5' if c=='a' else '1')*(z.count('5')+1-int(z.endswith('1')))

def words(P):
    # Enumerate block lists up to rotation. No quotient by reflection.
    alph=['0','1','5']
    for k in range(2,P+1):
        for w in ('54'+'5'*(k-2)+'0','54'+'5'*(k-1)+'1'):
            alph.extend([w,mir(w)])
    for k in range(1,P+1):
        for l in range(1,P+1):
            if k==l==1:continue
            for mid in ('0','51'):
                alph.append('54'+'5'*(k-1)+mid+'1'*(l-1)+'21')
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

def canon(s):
    return min(s[i:]+s[:i] for i in range(len(s)))

def independent(P):
    # Every trough has a horizontal. Between consecutive horizontals one
    # can rise and then fall, either run possibly empty. A nonempty run
    # containing a backward step has at least two letters and spends q-2
    # units of abscissa. Every component includes its initial horizontal.
    rises=['']
    for q in range(1,2*P+1):
        rises.append('5'*q)
        for a in range(1,q):rises.append('5'*a+'4'+'5'*(q-1-a))
    choices=[]
    for u in rises:
        for v in rises:
            s='0'+u+mir(v)
            x=len(s)+1-2*(s.count('4')+s.count('2'))
            if x>2*P or not legal(s) or '545121' in s:continue
            choices.append((s,x,len(v)-len(u)))
    result=set()
    def scan(s,x,n):
        if x==2*P:
            if n or ('4' not in s and '2' not in s):return
            if '54021' in s+s or '545121' in s+s:return
            if any(turn(s[i-2],s[i-1])==turn(s[i-1],c)==2 for i,c in enumerate(s)):return
            result.add(canon(s))
            return
        for z,w,k in choices:
            if x+w<=2*P:scan(s+z,x+w,n+k)
    scan('',0,0)
    return result

def compare(P):
    ws=list(words(P))
    a={canon(''.join(w)) for w in ws}
    b=independent(P)
    assert len(a)==len(ws)
    assert a==b,(len(a),len(b),list(a-b)[:3],list(b-a)[:3])
    return ws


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
    # Enforce the two tests independently of block indexing.
    for d,t in runs(s):
        assert t.count('2')+t.count('4')<=1

    # Scan all occurrences of both diagonals. Each must begin its unique turn.
    for w in (s,mir(s)):
        for i,c in enumerate(w):
            if c=='4':assert w[i-1]=='5'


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
        for f in (1,-1):
            if not shared(w) and (f==1)!=(name(w)=='a'):continue
            z=w if f==1 else mir(w)
            pp=pts if f==1 else pts[::-1]
            if shared(w):
                k=rise(z)
                u=2
                lift=pp[2:k+2]
            else:
                k=len(decode(w))
                lift=pp[2:-1]
                u=len(lift)-k+1
                assert u in (0,1)
            j=(index,f)
            marks[j]=(k,u,f,lift)
            for i,(x,n) in enumerate(lift):
                key=x%period,n
                assert key in old and key not in deleted and not core(*key)
                assert (x,n)==(lift[0][0]+f*i,lift[0][1]-i)
                deleted[key]=(f*(3 if k==1 else 1+int(i==k-1)),j,i)
        if shared(w) and '0' not in w:
            x,n=pts[2+rise(w)]
            key=x%period,n
            assert key in old and key not in deleted and not core(*key)
            f=1 if rise(w)>1 else -1
            deleted[key]=(4*f,(index,0),0)
    assert {z for z in old if not core(*z)}==set(deleted)
    for (x,n),(a,j,i) in deleted.items():
        contact=set()
        neighbours=set()
        for b in rays[x,n]:
            v,z=move((x,n),b)
            if core(v,z):
                neighbours.add((v-x,z-n))
                continue
            t,l,h=deleted[v%period,z]
            assert j[0]==l[0]
            contact.add((l,h))
        if abs(a)==4:
            assert core(x,n+2) and not neighbours
            want={((j[0],f),marks[j[0],f][0]-1) for f in (1,-1)}
        else:
            k,u,f,lift=marks[j]
            assert core(x+f,n+1) and not core(x-f,n+1)
            assert core(x+2*f,n)==(abs(a)==1)
            assert neighbours==set(V.supports(a))
            want={(j,h) for h in (i-1,i+1) if 0<=h<len(lift)}
            if u==2 and i==k-1:
                other=(j[0],-f)
                want.add((other,marks[other][0]-1))
                if '0' not in ws[j[0]]:want.add(((j[0],0),0))
        assert contact==want,(P,ws,a,j,i,contact,want)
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
    print("ideal lattice, period",P,"verified outer word",word if len(word)<20 else ("length",len(word)))


def classify(ws,marks):
    cases={}
    for j,(k,u,f,lift) in marks.items():
        def read(x,dx):
            w=ws[(j[0]+x*dx)%len(ws)]
            return name(w if dx>0 else mir(w))
        a=''.join(read(i,-f) for i in range(1,4))
        l=[idx for idx,p in enumerate(V.lefts,1) if all(c in ok for c,ok in zip(a,p))]
        assert len(l)==1
        right=u!=2 and read(1,f) in 'a5o'
        assert not (right and u)
        cases[j]=(l[0],right)
    pair={}
    for j,(l,right) in cases.items():
        if l not in (2,5):continue
        f=marks[j][2]
        h=((j[0]-3*f)%len(ws),-f)
        assert h!=j and marks[h][2]==-f and cases[h][0]==7-l
        pair[j]=h
    assert all(pair[pair[j]]==j for j in pair)
    # Independent budget using the first heights of full runs.
    def gain(r):
        return sum((54000,199000,234000,247000)[min(i,3)] for i in range(r))
    core=''.join(map(decode,ws))
    pot=sum(gain(len(t)) for d,t in runs(core) if d)
    reserve=sum(gain(marks[j][0])+180000*int(right)+190000*(l==5) for j,(l,right) in cases.items())
    assert reserve<=pot
    return cases


def direct(P,ws,stats):
    period=2*P
    height,deleted,marks=view(P,ws)
    cases=classify(ws,marks)
    for j,(k,u,f,lift) in marks.items():
        case,right=cases[j]
        stats[case]+=1
        left=V.lefts[case-1]
        hat=u==2 and '0' not in ws[j[0]]
        if u==2:right=(marks[j[0],-f][0]==1,hat)
        else:right=V.rights[0 if right else 1]
        seam=1 if case==1 else 3 if case==9 else 0
        for i,(x,n) in enumerate(lift):
            src=V.source(abs(deleted[x%period,n][0]),min(i,3),seam)
            bill=V.fees[1+int(len(lift)>1 or hat)] if src.corrected else V.fees[0]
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
                    if u==2 and i==k-1 and (a,v) in ((2,0),(1,-1)):continue
                    if j==index and i==h:stats['self']+=1
                    bill+=src.price(a,v,t*f,here)
            cap=src.cost(i,k-i,u,left,right)
            assert bill<=cap,(P,ws,j,i,bill,cap)
            stats['sites']+=1
            stats['tight']+=bill==cap
        if u==2:stats['point' if hat else 'flat']+=1
    for (x,n),(a,j,i) in deleted.items():
        if abs(a)!=4:continue
        f=a//4
        src=V.source(4,4,0)
        pay=V.fees[0]+sum(src.col(dx,height[(x+dx*f)%period]-n) for dx in range(-V.W,V.W+1))
        for (xx,nn),(t,h,u) in deleted.items():
            for v in range(x-V.W+(xx-x+V.W)%period,x+V.W+1,period):
                pay+=src.price((v-x)*f,nn-n,f*t)
        assert pay<=V.hatcost(marks[j[0],-f][0]==1)
        stats['hats']+=1
    stats['words']+=1

def run():
    lattice(3, [{0,2},{1,3},{2,4}], '01110544')
    lattice(3, [{0,2},{1,3},{0,2}], '01210554')
    lattice(4, [{0,2},{7,1,3},{2,4}], '0111005435')
    lattice(3, [{0},{1,5},{0,2},{1,5}],'112105545')
    for k in (2,3,8,41,100):
        for omega in (0,1):
            rows=([{0}] if omega else [])+[set(range(i-k, k-i+1, 2)) for i in range(k-1,-1,-1)]
            rows+=[set(range(1-k,k,2))]
            rows=[{x%(2*k+4) for x in row} for row in rows]
            # The usual starting point here is the left final site (or the extra summit).
            if not omega:rows=[{(x+1)%(2*k+4) for x in row} for row in rows]
            w=('1' if omega else '0')+'1'*(k-1)+'21'+'00'+'54'+'5'*(k-1)+('5' if omega else '')
            lattice(k+2,rows,w)
            assert len(w)-(k+2)==k+3+omega
    V.verify_duals()
    total=Counter()
    for p in range(3,8):
        s=Counter()
        for ws in compare(p):
            recognition(''.join(ws))
            direct(p,ws,s)
            if any(map(shared,ws)):
                s['joined']+=1
                if sum(map(len,ws))>p+5:s['beyond']+=1
        print("period",p,"cyclic lists",s['words'],"sources",s['sites'],
              "repeated self images",s['self'],"tight windows",s['tight'])
        print("joined lists",s['joined'],"above P+5",s['beyond'],"extra summits",s['hats'])
        total.update(s)
    print("counts by left case",[total[c] for c in range(1,10)])
    assert total['words']==25569 and all(total[c] for c in range(1,10))
    assert total[2]==total[5] and total['self']>0
    assert total['point']==2*total['hats'] and total['flat']>0
    print("totals",total['words'],total['sites'],total['hats'],total['joined'],total['beyond'])
    print("PASS")
if __name__=="__main__":run()
