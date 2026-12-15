console.log("A", // A second check, entirely fixed-point BigInt with complex error disks.
(()=>{
const assert=(ok,msg='check failed')=>{if(!ok)throw Error(msg)};
const N=640n,U=1n<<N,abs=x=>x<0n?-x:x, sq=x=>x*x;
const sqrt=n=>{assert(n>=0n);if(n<2n)return n;let x=1n<<BigInt((n.toString(2).length+1)>>1);
 for(;;){let y=(x+n/x)>>1n;if(y>=x)return x;x=y}};
class D{
 constructor(x,y=0n,e=0n){this.x=x;this.y=y;this.e=e}
 get lo(){assert(abs(this.y)<=this.e,'not real');return this.x-this.e}
 get hi(){assert(abs(this.y)<=this.e,'not real');return this.x+this.e}
 get m(){return abs(this.x)+abs(this.y)}
 num(){return Number(this.x)/Number(U)}
 add(b){b=z(b);return new D(this.x+b.x,this.y+b.y,this.e+b.e)}
 neg(){return new D(-this.x,-this.y,this.e)}
 sub(b){return this.add(z(b).neg())}
 scale(n){n=BigInt(n);return new D(this.x*n,this.y*n,this.e*abs(n))}
 cut(n){n=BigInt(n);return new D(this.x/n,this.y/n,3n+this.e/abs(n))}
 mul(b){if(typeof b==='number'&&Number.isInteger(b))return this.scale(b);b=z(b);
 let e=3n+((this.m*b.e+b.m*this.e+this.e*b.e)>>N);
 return new D((this.x*b.x-this.y*b.y)>>N,(this.x*b.y+this.y*b.x)>>N,e)}
 div(b){if(typeof b==='number'&&Number.isInteger(b))return this.cut(b);b=z(b);
 if(b.y!==0n)return this.mul(b.conj()).div(b.mul(b.conj()).re());
 assert(abs(b.x)>b.e,'zero denominator');
 let a=(this.x*U)/b.x,c=(this.y*U)/b.x;
 return new D(a,c,3n+(this.e*U+(abs(a)+abs(c)+2n)*b.e)/(abs(b.x)-b.e))}
 pow(n){if(n<0)return one.div(this.pow(-n));if(!n)return one;if(n===1)return this;
 let r=this.pow(n>>1);return n%2?r.mul(r).mul(this):r.mul(r)}
 conj(){return new D(this.x,-this.y,this.e)}
 i(){return new D(-this.y,this.x,this.e)}
 re(){return new D(this.x,0n,this.e)}
 im(){return new D(this.y,0n,this.e)}
 mod(){return new D(sqrt(sq(this.x)+sq(this.y)),0n,this.e+1n)}
 root(){let l=sqrt(this.lo*U),h=sqrt(this.hi*U)+1n;return new D((h+l)>>1n,0n,1n+((h-l)>>1n))}
 plusrad(e){return new D(this.x,this.y,this.e+e)}
 up(){return new D(this.hi)}
 down(){return new D(this.lo)}
 exp(){let y=this,d=0;while(y.m+y.e>U/16n){y=y.cut(2);d++}
 // degree 87, error <= 2/(16^88 88!) < 2^-640
 let s=one;for(let k=87;k>=1;k--)s=one.add(s.mul(y).cut(k));
 s=s.plusrad(1n);while(d-->0)s=s.mul(s);return s}
}
const z=x=>{if(x instanceof D)return x;if(typeof x==='number')assert(Number.isSafeInteger(x));
 if(typeof x==='string'&&x.includes('.')){let [a,b]=x.split('.');return z(BigInt(a+b)).cut(10n**BigInt(b.length))}
 return new D(BigInt(x)*U)};
const one=z(1),zero=z(0),arr=(n,f)=>Array.from({length:n},(_,i)=>f(i)),sum=xs=>xs.reduce((a,b)=>a.add(b),zero),mx=xs=>xs.reduce((a,b)=>a.hi>b.hi?a:b).up();
const facts=[1n];for(let i=1;i<=88;i++)facts.push(BigInt(i)*facts[i-1]);assert(facts[88]*16n**88n>2n*U);
const bin=(n,k)=>facts[n]/facts[k]/facts[n-k];
function series(x,sign){ // arctan or arctanh for |x|<=0.34
 assert(x.mod().hi<z('0.34').lo);
 let a=x.mul(x).mul(sign),y=zero;for(let i=223;i>=0;i--)y=y.mul(a).add(one.cut(2*i+1));
 return y.mul(x).plusrad(1n)
}
assert(2n*34n**449n*U < 100n**449n);
const pi=series(one.cut(5),-1).mul(16).sub(series(one.cut(239),-1).mul(4)),b=z(3).root().cut(2);
const ln2=series(one.cut(3),1).mul(2);
function ln(x){let j=0;while(x.x>=2n*U){x=x.cut(2);j++}while(x.x<U){x=x.mul(2);j--}
 return ln2.mul(j).add(series(x.sub(1).div(x.add(1)),1).mul(2))}
const sigma=z('0.34'),tau=z('0.54'),gamma=z('0.0014365'),free=z('0.15364'),d0=pi.div(b),D0=z('0.445'),sPi=sigma.mul(pi);
function eintBase(x){
 let h=one,s=ln(x).neg();for(let k=1;k<1200;k++){
 h=h.mul(x.neg()).cut(k);s=s.sub(h.cut(k));
 if(k>=170&&h.m+h.e<U/10n**86n)return s.plusrad(h.m+h.e)}
 throw Error('series length')
}
const eg=eintBase(z(170)).plusrad(z(-170).exp().hi/170n+1n);
function moments(s,needNeg=true){
 let t=d0.mul(s),e=t.neg().exp(),M={0:e.div(t)};
 for(let k=1;k<=11;k++)M[k]=M[k-1].mul(k).add(e).div(t);
 if(needNeg){M[-1]=eintBase(t).sub(eg);for(let k=-1;k>-6;k--)M[k-1]=M[k].mul(t).sub(e).cut(k)}
 return M
}
const shells={};for(let x=-8;x<=8;x++)for(let y=-8;y<=8;y++){let n=x*x+x*y+y*y;if(n>0&&n<=36)shells[n]=(shells[n]||0)+1}
function Z(q){let a=one.cut(q-1).sub(one.cut(q));
 for(let k of Object.keys(shells)){let m=moments(z(+k));a=a.add(m[q-1].add(m[-q]).mul(shells[k]))}
 let rem=z('-3.6').mul(37).exp().mul(6).div(one.sub(z('-3.6').exp()));
 return a.plusrad(rem.hi).mul(d0.pow(q)).cut(facts[q-1])
}
const Z6=Z(3),Z12=Z(6),alpha=Z6.div(Z12),d=alpha.mul(Z6),scale=d.mul(12),shift=D0.div(scale);
const A=d0.pow(6).div(Z12).cut(1440),B=d0.pow(3).div(Z6).cut(12);
const test=(v,l,h)=>{if(l!=null)assert(v.lo>z(l).hi,'lower '+v.num()+' <= '+l);if(h!=null)assert(v.hi<z(h).lo,'upper '+v.num()+' >= '+h);return v.num()};
const aStar=ln(alpha).cut(-6).exp();
test(aStar,'0.990193636287355187','0.990193636287355188');test(d.cut(-2),'-3.382123478611066302','-3.382123478611066301');test(alpha,'1.06091','1.061');assert(A.lo>0n&&A.hi<B.lo);
function laplace(s,side,n,bound=false,M=null){
 M=M||moments(s,side);let h=side?-6:5,l=side?-3:2,g=sPi.mul(s).exp();
 if(bound)return g.mul(d0.pow(n)).mul(A.mul(M[h+n]).add(B.mul(M[l+n])));
 return g.mul(sum(arr(n+1,i=>sPi.pow(n-i).mul(d0.neg().pow(i)).scale(bin(n,i)).mul(A.mul(M[h+i]).sub(B.mul(M[l+i]))))))
}
const log={lattice:[Z6.num(),Z12.num(),alpha.num(),aStar.num(),d.cut(-2).num()]};

const I=[0,1,3,4,7,9,12,13,16,19,21,25,27,28,31],F=I.slice(1,11),tails=I.map(n=>n<25?n+36:n),kap=pi.cut(36);
for(let i=0;i<36;i++)for(let j=0;j<36;j++)assert(I.includes((i*i+i*j+j*j)%36));
const freq=arr(31,j=>z(j-15).cut(18)),pts=arr(31,k=>z(18*(2*k+1)).cut(31));
function basis(s,n=null){
 let P=one,Dn=zero,sc=[];
 for(let i of I){if(n!==null&&i===n%36)continue;let u=s.sub(i).mul(kap).i().exp(),sn=u.im(),cs=u.re();
 P=P.mul(sn.pow(2)).mul(4);sc.push([sn,cs]);if(n!==null)Dn=Dn.add(kap.mul(cs).mul(2).div(sn))}
 if(n!==null)return [P.mul(kap.pow(2)).mul(4),Dn];
 return sc.slice(0,11).flatMap(([sn,cs])=>[P.mul(kap.div(sn).pow(2)),P.mul(kap).mul(cs).div(sn)]).concat(P)
}
const nodes={},data=n=>nodes[n]||(nodes[n]=basis(z(n),n));
function pair(n,x,y){let [q,dn]=data(n);return [x.div(q),y.sub(dn.mul(x)).div(q)]}
const samples=pts.map(s=>basis(s)),mat=freq.map(t=>pts.map(s=>t.mul(s).mul(pi).i().neg().exp().cut(31)));
const cols=arr(23,k=>mat.map(row=>sum(row.map((x,j)=>x.mul(samples[j][k])))));
function rates(k,t){let v=k.sub(t.i());return [[one,pi.mul(sigma.sub(v))],[one.div(b.mul(v)),pi.mul(sigma.sub(one.div(b.pow(2).mul(v))))]]}
const fast=freq.map(t=>rates(tau,t)),slow=freq.map(t=>rates(sigma,t)),dp=pi.mul(tau.sub(sigma));
const finite=cols.map((col,k)=>F.flatMap(n=>{
 let v=zero,w=zero;
 col.forEach((c,j)=>{let [a,h]=(k===22?slow:fast)[j][1],u=h.add(dp),y=c.mul(a).mul(u.mul(n).exp());v=v.add(y);w=w.add(y.mul(u))});
 return pair(n,v.re(),w.re())
}));
function target(n,side){let v=laplace(z(n),side,0),u=laplace(z(n),side,1);
 if(n===1&&!side){let x=shift.mul(sPi.exp());v=v.add(x);u=u.add(x.mul(sPi))}
 let h=dp.mul(n).exp();return pair(n,v.mul(h),u.add(v.mul(dp)).mul(h))
}
const rhs=arr(2,side=>F.flatMap(n=>target(n,side)).map((x,i)=>x.sub(finite[22][i].mul(gamma)).mul(1-2*side).sub(finite[0][i].mul(free))));
function invert(s){
 let mat=arr(20,i=>arr(40,j=>j>=20?z(+(i===j-20)):finite[j+2][i].mul(s).add(+(i===j))));
 for(let j=0;j<20;j++){
 let p=j;for(let k=j+1;k<20;k++)if(abs(mat[k][j].x)>abs(mat[p][j].x))p=k;
 [mat[p],mat[j]]=[mat[j],mat[p]];let y=mat[j][j];mat[j]=mat[j].map(x=>x.div(y));mat[j][j]=one;
 for(let i=0;i<20;i++)if(i!==j){let a=mat[i][j];for(let k=j+1;k<40;k++)mat[i][k]=mat[i][k].sub(a.mul(mat[j][k]));mat[i][j]=zero}
 }
 let inv=mat.map(row=>row.slice(20)),norm=mx(arr(20,j=>sum(inv.map(row=>row[j].mod()))));
 return [inv.map(row=>sum(row.map((x,i)=>x.mul(rhs[0][i].add(rhs[1][i].mul(s)))))),norm]
}
const [pl,np]=invert(1),[mi,nm]=invert(-1);
const coef=[1,-1].map(s=>[free,zero,...pl.map((x,k)=>x.add(mi[k].mul(s)).cut(2)),gamma.mul(-s)]);
const total=mx(coef.map(c=>sum(c.slice(0,22).map(x=>x.mod()))));
log.finite=[test(np,null,'16.16'),test(nm,null,'3.89'),test(total,null,'1.50')];
const masses=arr(15,j=>cols[22][16+j].mod().add(cols[22][14-j].mod()));
const bands=arr(15,j=>[pi.cut(18).pow(2).mul(sum(masses.slice(j).map((x,k)=>x.mul(2*k+1).cut(2)))),pi.cut(18).mul(sum(masses.slice(j)))]);
for(let h of [0,1])test(sum(bands.map(w=>w[h])),null,'123');
function exchange(k,v,j,isBand,tail){
 let lo=z(isBand?j-1:j).cut(18),hi=z(j).cut(18),X=t=>one.div(b.pow(2).mul(k.pow(2).add(t.pow(2))));
 let e=pi.mul(k.mul(X(hi)).sub(v));assert(e.lo>0n);
 let amp=X(lo).root(),slope=pi.mul(v.pow(2).add(z(4).cut(3).sub(k.mul(v).mul(2)).mul(X(lo))).root());
 let a=sum((tail?tails:F).map(n=>{let [q,dn]=data(n);return dn.mod().add(1).add(slope).mul(amp).mul(e.mul(-n).exp()).div(q)}));
 return tail?a.div(one.sub(e.mul(-36).exp())):a
}
function rational(tail){let costs=arr(15,j=>exchange(sigma,tail?sigma:tau,j+1,true,tail));return mx([0,1].map(h=>sum(bands.map((w,j)=>w[h].mul(costs[j])))))}
function trig(sl){let costs=freq.map((_,j)=>exchange(sl?sigma:tau,sigma,Math.abs(j-15),false,true));return mx((sl?cols.slice(22):cols.slice(0,22)).map(c=>sum(c.map((x,j)=>x.mod().mul(costs[j])))))}
const bf=rational(false),bt=rational(true),ct=trig(false),cp=trig(true),repeat=one.add(dp).div(dp.mul(36).exp().sub(1));
const tu=mx(I.map(n=>data(n)[1].mod().add(1).div(data(n)[0]))),step=sPi.sub(d0).exp();
const r0=tu.mul(mx([0,1].map(side=>laplace(z(25),side,0,true).add(laplace(z(25),side,1,true))))).div(one.sub(step));
const contr=bt.add(ct.add(repeat).mul(np.add(nm)).mul(bf)),dt=total.mul(ct.add(repeat)).add(gamma.mul(cp)).add(r0).div(one.sub(contr)),df=np.add(nm).mul(bf).mul(dt);
log.operators=[bf,bt,ct,cp,repeat,r0,contr,dt,df].map((v,i)=>test(v,0,['376','0.000000025','0.000000000000007','0.000000127','0.000000000245','0.00000000000000000000000000011','0.0000019','0.00000000059','0.0000045'][i]));

const tailErr=z('0.00000000059'),fastErr=z('0.0000045'),aSlow=pi.mul(5).cut(6);
assert(z(4).cut(3).sub(sigma.mul(sigma).mul(2)).lo>0n);test(one.div(b.mul(sigma)),0,4);test(pi.mul(one.div(b.pow(2).mul(sigma)).sub(sigma)),0,14);
test(pi.mul(sigma.div(b.pow(2).mul(sigma.pow(2).add(z(25).cut(36)))).sub(sigma)),'0.6',null);
// Frequencies >= 0, with conjugates combined using the reality of all samples.
const waves=[];
for(let j=15;j<=30;j++)for(let mode=0;mode<=1;mode++)for(let sl=0;sl<=1;sl++){
 let [amp,h]=(sl?slow:fast)[j][mode];if(sl&&!mode)h=pi.mul(freq[j]).i();
 assert((!mode&&sl)||h.re().hi<=0n);
 let cm=[0,1].map(side=>{let cc=coef[side^mode],a=sl?cc[22].mul(cols[22][j]):sum(cc.slice(0,22).map((v,k)=>v.mul(cols[k][j])));
 return a.mul(amp).scale((2*side-1)*(j===15?1:2))});
 waves.push({j,mode,sl,amp,h,cm,co:cm.map(v=>arr(6,k=>v.mul(h.pow(k)))),hc:arr(6,k=>amp.mod().mul(h.mod().pow(k)).scale(j===15?1:2))})
}
const colM=cols.slice(2,22).map(c=>c.slice(15).map(u=>u.mod().up()));
const factorCache=new Map;
function fac(s){
 let key=s.x.toString()+'-'+s.e.toString();if(factorCache.has(key))return factorCache.get(key);
 let v=waves.map(w=>w.h.mul(s).exp());if(factorCache.size<2500)factorCache.set(key,v);return v
}
function advance(fa,diff){let g=fac(diff);return fa.map((v,i)=>v.mul(g[i]))}
function ctx(s,side,v=null){
 const m=moments(s,side),ep=v||fac(s),mods=ep.map(x=>x.mod().up()),ds={},us={},es={};
 function der(k){return ds[k]||(ds[k]=laplace(s,side,k,false,m).add(sum(ep.map((x,i)=>x.mul(waves[i].co[side][k]).re()))))}
 function un(k,drop=false){let key=k+(drop?10:0);return us[key]||(us[key]=laplace(s,side,k,true,m).add(sum(waves.map((w,i)=>drop&&w.sl&&!w.mode?zero:mods[i].mul(w.co[side][k].mod())))).up())}
 function err(k){if(es[k])return es[k];
 let main=zero;
 for(let mode=0;mode<=1;mode++){
 let row=arr(16,j=>{let i=j*4+mode*2;return waves[i].hc[k].mul(mods[i]).hi});
 let best=0n;
 for(let c of colM){let q=0n;for(let i=0;i<16;i++)q+=c[i].x*row[i];if(q>best)best=q}
 main=main.add(new D((best>>N)+1n))
 }
 return es[k]=main.mul(fastErr).add(tailErr.mul(123).mul(aSlow.pow(k).add(s.mul(-3).cut(5).exp().mul(4*14**k)))).up()
 }
 return {s,ep,der,un,err}
}
const atZero=ctx(z('0.001'),1);
const half=z('0.0005');
const errorOrigin=fastErr.mul(sum([0,1].map(mode=>mx(colM.map(c=>sum(c.map((x,j)=>x.mul(waves[j*4+2*mode].hc[1])))))))).add(tailErr.mul(123).mul(aSlow.add(56)));
const dmin=laplace(atZero.s,1,1).sub(errorOrigin).add(sum(waves.map(w=>w.co[1][1].mul(w.h.mul(half).exp()).re().sub(half.mul(w.co[1][2].mod())))));
log.derivative=test(dmin,'0.58',null);
function barrier(a,r,roots,low){
 let best=z(10000);
 roots.forEach((n,i)=>{
 for(let v of [i?(n+roots[i-1])/2:a,i+1<roots.length?(n+roots[i+1])/2:r]){
 let x=z(String(v)),val=v===n?data(n)[0]:basis(x)[22].div(x.sub(n).pow(2));
 test(val,low,null);if(val.lo<best.lo)best=val
 }
 });
 return best.num()
}
log.sine=[barrier('14.5',23,[16,19,21],3),barrier(0,36,I.concat(36),'0.054')];
log.far=['14.5','23'].map((n,i)=>[0,1].map(side=>{let c=ctx(z(n),side);let y=c.un(2,true).add(c.err(2)).cut(2);assert(y.hi<gamma.mul(i?z('0.054'):z(3)).lo);return y.num()}));

const contacts=F.slice(0,7);
function cover(a,b1,side,order,kind){
 let shifted=!!kind,anchors=shifted?[1]:contacts.slice(side?0:1),cache=new Map;
 function jet(c,k){return shifted?c.der(k).add(shift.mul(sPi.mul(c.s).exp()).mul(sPi.pow(k))):c.der(k)}
 function rec(left,t,depth){
 let a=left.s,h=t.sub(a).cut(2),s=a.add(h),m=ctx(s,side,advance(left.ep,h)),k=order;
 let v=jet(m,k),d1=jet(m,k+1),d2=jet(m,k+2),uniform=left.un(k+3);
 if(shifted)uniform=uniform.add(shift.mul(sPi.mul(t).exp()).mul(sPi.pow(k+3)));
 let rest=h.pow(2).mul(d2.lo<0n?d2.down():zero).cut(2).sub(h.pow(3).mul(uniform).cut(6));
 let val=v.sub(h.mul(d1.mod())).add(rest).sub(left.err(k)).down();
 if(k===0){
 let n=anchors.reduce((i,j)=>abs(s.x-U*BigInt(i))<abs(s.x-U*BigInt(j))?i:j);
 if(!cache.has(n))cache.set(n,ctx(z(n),side));
 let c=cache.get(n),u=jet(c,0),slope=jet(c,1),err=(a.hi<=c.s.lo?left:a.lo>=c.s.hi?c:null);
 if(!err)err=ctx(new D(a.lo<c.s.lo?a.lo:c.s.lo),side);
 let dist=mx([a.sub(n).mod(),t.sub(n).mod()]);
 let alt=v.sub(u).sub(s.sub(n).mul(slope)).sub(h.mul(d1.sub(slope).mod())).add(rest).sub(dist.pow(2).mul(err.err(2)).cut(2));
 if(alt.lo>val.lo)val=alt.down()
 }
 if(shifted&&val.lo>0n){
 let lb=val.mul(scale).mul(sPi.mul(t).neg().exp()),l=a.root(),u=t.root();
 if(kind==='jet')val=lb.mul(l.add(1).pow(2)).mul(a.pow(4)).cut(2).sub(36);
 else if(kind==='outer'){let x=t.cut(2).root();assert(x.hi<one.lo);val=lb.sub(D0).add(x.sub(1).pow(2).div(x.pow(8)))}
 else val=lb.mul(a.pow(4)).sub(mx([l.sub(1).pow(2),u.sub(1).pow(2)]).mul(36))
 }
 if(val.lo>0n)return 1;
 assert(depth<28,'unproved '+kind+' '+a.num()+' '+t.num());
 return rec(left,s,depth+1)+rec(m,t,depth+1)
 }
 return rec(ctx(a,side),b1,0)
}
function outer(side){
 let l=side?z('0.001'):z('1.31').pow(2),e=one.cut(16),n=0;
 for(let k of contacts.slice(side?0:1)){let a=z(k).sub(e),b=z(k).add(e);n+=cover(l,a,side,0)+cover(a,b,side,2);l=b}
 return n+cover(l,z('14.5'),side,0)
}
const ids=[['0.855','0.999','left'],['0.999','1.001','jet'],['1.001','1.31','right'],['1.2091','1.31','outer']];
function doNear([a,r,k]){return cover(z(a).pow(2),z(r).pow(2),0,k==='jet'?2:0,k)}

log.compact=[outer(0),outer(1)];
log.near=ids.map(doNear);
return log
})());

console.log("B", (()=>{
const abs=x=>x<0n?-x:x, max=(...ar)=>ar.reduce((x,y)=>x>y?x:y), min=(...ar)=>ar.reduce((x,y)=>x<y?x:y);
const chk=(s,m="failure")=>{if(!s)throw Error(m)};
function div(a,b){return a>=0n?a/b:-((-a+b-1n)/b)}
const gcd=(a,b)=>b?gcd(b,a%b):abs(a),isqrt=x=>{if(x<2n)return x;let y=1n<<BigInt(Math.ceil(x.toString(2).length/2));while(true){let z=(y+x/y)/2n;if(z>=y)return y;y=z}};
class Fr{
 constructor(n,d=1n){n=BigInt(n);d=BigInt(d);const g=gcd(n,d)*(d<0n?-1n:1n);chk(g!==0n&&d!==0n);this.n=n/g;this.d=d/g}
 add(x){x=f(x);return f(this.n*x.d+x.n*this.d,this.d*x.d)}
 sub(x){x=f(x);return f(this.n*x.d-x.n*this.d,this.d*x.d)}
 mul(x){x=f(x);return f(this.n*x.n,this.d*x.d)}
 div(x){x=f(x);return f(this.n*x.d,this.d*x.n)}
 pow(x){x=BigInt(x);return x<0n?f(this.d**-x,this.n**-x):f(this.n**x,this.d**x)}
 l(){return div(this.n,this.d)}
 h(){return -div(-this.n,this.d)}
 lt(x){x=f(x);return this.n*x.d<x.n*this.d}
 toString(){return this.n+'/'+this.d}
 flt(){return Number(this.n)/Number(this.d)}
}
function f(x,y){return x instanceof Fr?x:new Fr(x,y)}

const S=10000000n,R=f(183,100),w=R.sub(f(1,2)),p=f(6,100),A=f(106091,100000).div(f(855,1000).pow(6));
const L=f(2).mul(p.mul(6).div(R).add(1)),T=w.pow(-4).mul(2).mul(f(1).sub(w.pow(-2).div(2)));
const atan=(y,n)=>{let s=f(0);for(let k=0;k<n;k++)s=s.add(f((-1n)**BigInt(k),BigInt(2*k+1)*BigInt(y)**BigInt(2*k+1)));return s}
const pi1=f(3141592653589793238n,10n**18n),pi2=pi1.add(f(1,10n**18n));
chk(pi1.lt(atan(5,16).mul(16).sub(atan(239,5).mul(4))));chk(atan(5,17).mul(16).sub(atan(239,4).mul(4)).lt(pi2));
let grid=[];
for(let j=0;j<=360;j++){
 let x=pi1.mul(j).div(360),r=x.pow(2),v=f(1),s=f(1);
 for(let k=1;k<=15;k++){v=v.mul(r).div(-2*k*(2*k-1));s=s.add(v)}
 let a=BigInt(Math.round(Math.cos(j*Math.PI/360)*1e7)-2);
 chk(f(a,S).lt(s.sub(f(1,10n**18n)))&&s.sub(v).add(f(1,10n**18n)).lt(f(a+4n,S)));
 grid.push(a);
}
grid.push(...grid.slice(0,-1).reverse());
const gap=Array.from({length:166},()=>[]);
for(let i=0;i<166;i++)for(let j=0;j<=i;j++){
 let k=0;
 for(let a=200+i;a<=201+i;a++)for(let b=200+j;b<=201+j;b++){
  const n=BigInt(a*a+b*b-40000)*S,d=BigInt(2*a*b);
  let l=0,h=360;while(h-l>1){let m=(l+h)>>1;if(grid[m]*d>n)l=m;else h=m}
  k=k?Math.min(k,l):l;
 }
 chk(k>1);gap[i][j]=gap[j][i]=k;
}
let B=[],ep=[],rem=[];
for(let i=0;i<=166;i++){
 let r=f(i+200,200),a=r.pow(-6).mul(2).sub(A.mul(r.pow(-12))),b=p.mul(12).mul(r.pow(-7).sub(A.mul(r.pow(-13))));
 ep.push([a.mul(S).h(),b.mul(S).l(),b.mul(S).h()]);
 rem.push(r.pow(-8).mul(84).add(A.mul(156).mul(r.pow(-14))).add(p.mul(12).mul(r.pow(-9).mul(56).add(A.mul(182).mul(r.pow(-15))))).mul(S).div(320000).h());
 if(i==166)break;
 let y=400+2*i,q=0n;
 for(let n=532;n<932;n++){
 let m=S*S;for(let t of [n,n+1])for(let r0 of [y,y+2])m=min(m,div(BigInt(40000-(t-r0)**2)*S*S,BigInt(t*r0)));
 if(m<=0n)continue;
 let phi=isqrt(m), z=f(n+1,400);
 q+=L.mul(phi).mul(f(2*n+1,160000)).mul(z.pow(-6).sub(z.pow(-8).mul(f(3,4)))).mul(f(14,11)).l();
 }
 B.push(q);
}
let best=Array.from({length:720},()=>new Array(166).fill(-1e13));
for(let j=1;j<720;j++){
 let lo=min(grid[j],grid[j+1]),hi=max(grid[j],grid[j+1])+4n;
 function e(i){let [a,l,h]=ep[i];return a-div(min(-l*lo,-l*hi,-h*lo,-h*hi),S)+1n}
 for(let i=0;i<166;i++){
 best[j][i]=best[j-1][i];
 if(j<gap[i][0]||720-j<gap[i][0])continue;
 let b0=0;for(let r=0;r<166;r++)if(j>gap[i][r])b0=Math.max(b0,best[j-gap[i][r]][r]);
 let reward=max(e(i),e(i+1))+rem[i]-B[i];chk(abs(reward)<20n*S);
 best[j][i]=Math.max(best[j][i],b0+Number(reward));
 }
}
let score=Math.max(0,...best[719]),U=L.mul(T).add(f(BigInt(score)-B[0],S));
let a82=f(106091,100000).div(f(82,100).pow(6)),test=x=>x.mul(f(172,100)).sub(f(272,100));
chk(U.lt(f(318,100))&&f(328,100).lt(test(a82)));
chk(f(3382,1000).lt(A.pow(2).mul(f(172,100)))&&f(319,100).lt(test(A).add(f(3382,1000).div(A))));
const x=f(1,4).div(R.pow(2));
chk(f(3).mul(x.mul(2).add(1).add(x.pow(2).div(3))).lt(f(9,2).sub(x.mul(6)).add(x.pow(2).mul(4)).sub(x.pow(3)).mul(f(1).sub(x).pow(2))));
return [score,Number(B[0]),U.toString(),U.flt()];
})());

console.log("C1", (()=>{
const abs=x=>x<0n?-x:x, max=(...ar)=>ar.reduce((x,y)=>x>y?x:y), min=(...ar)=>ar.reduce((x,y)=>x<y?x:y);
const chk=(s,m="failure")=>{if(!s)throw Error(m)};
function div(a,b){return a>=0n?a/b:-((-a+b-1n)/b)}
const gcd=(a,b)=>b?gcd(b,a%b):abs(a),isqrt=x=>{if(x<2n)return x;let y=1n<<BigInt(Math.ceil(x.toString(2).length/2));while(true){let z=(y+x/y)/2n;if(z>=y)return y;y=z}};
class Fr{
 constructor(n,d=1n){n=BigInt(n);d=BigInt(d);const g=gcd(n,d)*(d<0n?-1n:1n);chk(g!==0n&&d!==0n);this.n=n/g;this.d=d/g}
 add(x){x=f(x);return f(this.n*x.d+x.n*this.d,this.d*x.d)}
 sub(x){x=f(x);return f(this.n*x.d-x.n*this.d,this.d*x.d)}
 mul(x){x=f(x);return f(this.n*x.n,this.d*x.d)}
 div(x){x=f(x);return f(this.n*x.d,this.d*x.n)}
 pow(x){x=BigInt(x);return x<0n?f(this.d**-x,this.n**-x):f(this.n**x,this.d**x)}
 l(){return div(this.n,this.d)}
 h(){return -div(-this.n,this.d)}
 lt(x){x=f(x);return this.n*x.d<x.n*this.d}
 toString(){return this.n+'/'+this.d}
 flt(){return Number(this.n)/Number(this.d)}
}
function f(x,y){return x instanceof Fr?x:new Fr(x,y)}

const E=[4096,64,1];
const mono=(i=0,v=1n)=>new Map([[i,v]]), add=(...ms)=>{let r=new Map;for(let m of ms)for(let [e,c] of m){let v=(r.get(e)||0n)+c;if(v)r.set(e,v);else r.delete(e)}return r};
const mul=(...ms)=>ms.reduce((a,b)=>{if(typeof b!=="object")b=mono(0,BigInt(b));let r=new Map;for(let [e,c] of a)for(let [j,k] of b){let v=(r.get(e+j)||0n)+c*k;if(v)r.set(e+j,v);else r.delete(e+j)}return r},mono());
const pow=(a,n)=>mul(...Array(n).fill(a));
const x=E.map(e=>add(mono(),mono(e))),F=E.map(e=>add(mono(),mono(e,-5n),mono(2*e,-32n))),G=E.map((e,i)=>mul(add(mono(0,99n),mono(e,66n)),mono(2*e),pow(x[(i+1)%3],8),pow(x[(i+2)%3],8)));
let P=pow(add(...G),2);
for(let i=0;i<3;i++){
 let j=(i+1)%3,k=(i+2)%3,a=x[i],b=x[j],z=x[k],h=add(pow(z,2),mul(-1,pow(a,2)),mul(-1,pow(b,2)));
 let sq=mul(F[i],F[i],pow(a,16),pow(b,16),pow(z,16));
 let mix=mul(F[i],F[j],pow(z,16),add(...[0,1,2].map(q=>mul([1,-5,5][q],pow(h,5-2*q),pow(a,11+2*q),pow(b,11+2*q)))));
 P=add(P,mul(-1,sq),mul(-1,mix));
}
let U=Array.from(P,([e,d])=>[e>>12,(e>>6)&63,e&63,d]);
let deg=U.map(([i,j,k])=>i+j+k);
chk(Math.min(...deg)==4&&Math.max(...deg)==52);
let C=[[1n]];for(let i=1;i<=52;i++)C[i]=Array.from({length:i+1},(_,j)=>(C[i-1][j-1]||0n)+(C[i-1][j]||0n));
let ps=[-29n,24n,200n].map(a=>Array.from({length:53},(_,i)=>a**BigInt(i))),ans=[];
for(let a of [0,1])for(let b of [0,1])for(let c of [0,1])if(b<=c){
 let m=new Map(U.map(([i,j,k,v])=>[(i+j+k-4)*4096+j*64+k,v*ps[a][i]*ps[b][j]*ps[c][k]*ps[2][52-i-j-k]]));
 chk(m.size===P.size);
 for(let e of E){
 let hi=0;for(let j of m.keys())hi=Math.max(hi,Math.floor(j/e)%64);
 let out=new Map;
 for(let [j,v] of m){
 let d=Math.floor(j/e)%64;
 for(let k=0;k<=hi-d;k++)out.set(j+e*k,(out.get(j+e*k)||0n)+v*C[hi-d][k]);
 }
 m=out;
 }
 let count=0;for(let v of m.values()){chk(v>=0n);if(v)count++}ans.push(count)
}
return [P.size,ans];
})());

console.log("C2", (()=>{
const abs=x=>x<0n?-x:x, max=(...ar)=>ar.reduce((x,y)=>x>y?x:y), min=(...ar)=>ar.reduce((x,y)=>x<y?x:y);
const chk=(s,m="failure")=>{if(!s)throw Error(m)};
function div(a,b){return a>=0n?a/b:-((-a+b-1n)/b)}
const gcd=(a,b)=>b?gcd(b,a%b):abs(a),isqrt=x=>{if(x<2n)return x;let y=1n<<BigInt(Math.ceil(x.toString(2).length/2));while(true){let z=(y+x/y)/2n;if(z>=y)return y;y=z}};
class Fr{
 constructor(n,d=1n){n=BigInt(n);d=BigInt(d);const g=gcd(n,d)*(d<0n?-1n:1n);chk(g!==0n&&d!==0n);this.n=n/g;this.d=d/g}
 add(x){x=f(x);return f(this.n*x.d+x.n*this.d,this.d*x.d)}
 sub(x){x=f(x);return f(this.n*x.d-x.n*this.d,this.d*x.d)}
 mul(x){x=f(x);return f(this.n*x.n,this.d*x.d)}
 div(x){x=f(x);return f(this.n*x.d,this.d*x.n)}
 pow(x){x=BigInt(x);return x<0n?f(this.d**-x,this.n**-x):f(this.n**x,this.d**x)}
 l(){return div(this.n,this.d)}
 h(){return -div(-this.n,this.d)}
 lt(x){x=f(x);return this.n*x.d<x.n*this.d}
 toString(){return this.n+'/'+this.d}
 flt(){return Number(this.n)/Number(this.d)}
}
function f(x,y){return x instanceof Fr?x:new Fr(x,y)}

const S=10n**14n,U=S/10000n;
const R=[11200,13000,13100,15000,18300,18500,18700,19000,19200,19400,19600,20000,20200,20400,20700,21000,22400].map(x=>BigInt(x)*U);
const V=[-608,-5700,-5810,-7900,-7900,-3700,-800,3300,5500,7000,7900,7900,7000,5600,2900,0,0].map(x=>BigInt(x)*U);
const mag=([l,h])=>max(abs(l),abs(h)),mul=([a,b],[c,d])=>{let v=[a*c,a*d,b*c,b*d];return [div(min(...v),S),-div(-max(...v),S)]};
let W=(x,d=36n)=>d*(x-S)**2n*S**7n/x**8n,vert=S*59n/64n;
function bounds([l,h],k=-1){
 let val=k<0?x=>S-5n*(x-S)-32n*(x-S)**2n/S:x=>V[k]+div((V[k+1]-V[k])*(x-R[k]),R[k+1]-R[k]);
 let a=val(l),b=val(h),v=k<0?[min(a,b)-1n,max(a,b,l<=vert&&h>=vert?val(vert):0n)]:[min(a,b),max(a,b)+1n];
 let w=k>=2?4450n*U:l<=S&&h>=S?0n:h<=9300n*U?W(h,32n):min(W(l),W(h));
 return [v,w]
}
function one([a,b],k=-1,dep=0){
 let [v,w]=bounds([a,b],k);if(mag(v)-3n*w<=(k<0?10700n:-5350n)*U)return 1;
 let m=(a+b)/2n;chk(m>a&&dep<25);return one([a,m],k,dep+1)+one([m,b],k,dep+1)
}
const zm=isqrt(5n*S*S),j1=(zm+S)/4n,j2=(zm-S)/4n;
const T=x=>div(16n*x**5n-20n*x**3n*S*S+5n*x*S**4n,S**4n);
function angle(l,h){l=max(-S,l);h=min(S,h);if(l>h)return [-S,S];let a=min(T(l),T(h)),b=max(T(l),T(h))+1n;for(let [z,v] of [[j1,-S],[j2,S],[-1n-j2,-S],[-1n-j1,S]])if(l<=z+1n&&z<=h){a=min(a,v);b=max(b,v)}return [a,b]}
const cu=(x,y,z)=>div((x*x+y*y-z*z)*S,2n*x*y);
const short=([a,b],[c,d],[e,h])=>angle(cu(a,c,h),-div((e*e-b*b-d*d)*S,2n*b*d));
function long([a,b],[c,d],[e,h]){
 let l=min(cu(a,e,d),cu(b,e,d));if(a*a<=e*e-d*d&&e*e-d*d<=b*b)l=isqrt((e*e-d*d)*S*S/(e*e));
 return angle(l,max(cu(a,h,c),cu(b,h,c))+1n)
}
let maxd=0;
function three([x,y,z],k,dep=0){
 maxd=Math.max(maxd,dep);
 if(x[0]>y[1]||x[1]+y[1]<z[0])return 1;
 let [a,q]=bounds(x),[b,r]=bounds(y),[c,s]=bounds(z,k),I=3n*(q+r+s);
 if(mag(a)+mag(b)+mag(c)<=I)return 1;
 let A=mag(a)**2n+mag(b)**2n+mag(c)**2n-2n*S*(mul(mul(a,b),short(x,y,z))[0]+mul(mul(a,c),long(x,y,z))[0]+mul(mul(b,c),long(y,x,z))[0]);
 if(A<=I*I)return 1;
 let p=[x,y,z],w=p.map(([i,j])=>j-i),u=w.indexOf(max(...w)),[l,h]=p[u],m=(l+h)/2n;chk(l<m&&dep<69);p[u]=[l,m];let ans=three(p,k,dep+1);p[u]=[m,h];return ans+three(p,k,dep+1)
}
let shortgrid=[[8550n*U,9300n*U],[9300n*U,S],[S,R[0]]];
let n=shortgrid.reduce((a,q)=>a+one(q),0),N=0;
for(let k=0;k<R.length-1;k++){
 let z=[R[k],R[k+1]];n+=one(z,k);
 for(let x of shortgrid)for(let y of shortgrid)if(x[0]<=y[0])N+=three([x,y,z],k)
}
return [n,N,maxd]
})());

console.log("G", (()=>{
const abs=x=>x<0n?-x:x, max=(...ar)=>ar.reduce((x,y)=>x>y?x:y), min=(...ar)=>ar.reduce((x,y)=>x<y?x:y);
const chk=(s,m="failure")=>{if(!s)throw Error(m)};
function div(a,b){return a>=0n?a/b:-((-a+b-1n)/b)}
const gcd=(a,b)=>b?gcd(b,a%b):abs(a),isqrt=x=>{if(x<2n)return x;let y=1n<<BigInt(Math.ceil(x.toString(2).length/2));while(true){let z=(y+x/y)/2n;if(z>=y)return y;y=z}};
class Fr{
 constructor(n,d=1n){n=BigInt(n);d=BigInt(d);const g=gcd(n,d)*(d<0n?-1n:1n);chk(g!==0n&&d!==0n);this.n=n/g;this.d=d/g}
 add(x){x=f(x);return f(this.n*x.d+x.n*this.d,this.d*x.d)}
 sub(x){x=f(x);return f(this.n*x.d-x.n*this.d,this.d*x.d)}
 mul(x){x=f(x);return f(this.n*x.n,this.d*x.d)}
 div(x){x=f(x);return f(this.n*x.d,this.d*x.n)}
 pow(x){x=BigInt(x);return x<0n?f(this.d**-x,this.n**-x):f(this.n**x,this.d**x)}
 l(){return div(this.n,this.d)}
 h(){return -div(-this.n,this.d)}
 lt(x){x=f(x);return this.n*x.d<x.n*this.d}
 toString(){return this.n+'/'+this.d}
 flt(){return Number(this.n)/Number(this.d)}
}
function f(x,y){return x instanceof Fr?x:new Fr(x,y)}

const b=f(866,1000),M=f(22,15),counts={};chk(b.pow(2).lt(f(3,4)));
for(let i=-6;i<=6;i++)for(let j=-6;j<=6;j++){
 let n=i*i+i*j+j*j;if(n>0&&n<25)counts[n]=(counts[n]||0)+1
}
let rows=[];
for(let k of Object.keys(counts)){
 let n=BigInt(k),r=f(isqrt(n*100000000n-1n)+1n,10000),x=f(1061,1000n*n**3n);
 let u=n===1n?f(1):f(1).sub(f(1).sub(x).pow(2));
 rows.push(Number(u.mul(r).mul(counts[k]).div(b.mul(6)).mul(1000000).h()))
}
const subtotal=rows.reduce((x,y)=>x+y,0),tail=f(2122,1000).mul(8).div(b.mul(18).mul(f(9,2).pow(3)));
chk(subtotal===1453487&&tail.lt(f(12,1000))&&tail.add(f(subtotal,1000000)).lt(M));
const S3=f(1732,1000),U3=f(1733,1000),L7=f(2645,1000),L5=f(2236,1000);
chk(S3.pow(2).lt(3)&&f(3).lt(U3.pow(2))&&L7.pow(2).lt(7)&&L5.pow(2).lt(5));
const q=f(2122,1000);
const first=q.mul(f(1,9).div(S3).add(f(1,32))).add(1).div(b);
const rem=q.mul(8).div(b.mul(18).mul(L7.sub(f(1,2)).pow(3)));
chk(first.add(rem).lt(f(3,2)));
const ratio=U3.mul(2).div(f(314,100)),Pm=f(22,7);
const speed2=f(1,4).add(ratio.sub(1).pow(2).mul(f(3,4)));
const span2=f(1).sub(b).pow(2).add(Pm.div(36).pow(2));
const speed=f(51,100),span=f(16,100),switchValue=L5.add(1).div(20);
chk(speed2.lt(speed.pow(2)) && span2.lt(span.pow(2)));
chk(speed.mul(Pm).div(10).lt(switchValue) && span.lt(switchValue));
const gap=f(1,6).sub(M.div(10)),short=f(1,6).sub(f(3,20));
chk(gap.toString()==='1/50'&&short.toString()==='1/60');
return {rows,tail:tail.toString(),shortUpper:first.add(rem).flt(),
fullUpper:f(subtotal,1000000).add(tail).flt(),speed2:speed2.flt(),span2:span2.flt(),
shortGap:short.toString(),gap:gap.toString()};
})());
