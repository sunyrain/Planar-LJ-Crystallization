/* Triangular Grids, Part XXII. Lengths in thousandths, scores in
   millionths. C11, e.g. cc -O3 -UNDEBUG -std=c11 joint.c -o joint
   The separate scalar inequalities are checked by coupling.py. */
#include <assert.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#ifdef NDEBUG
#error Enable assertions to check the inequalities.
#endif
_Static_assert(INT_MAX >= 2147483647, "32-bit int required");

enum { Q=1000000, SEP=880, WIDTH=760, FIRST=630, OVERLAP=130,
       HALF=4800, NN=152, MAXD=501, ARC=256, LAST=1000000 };
static int imax(int a,int b){ return a>b?a:b; }
static int imin(int a,int b){ return a<b?a:b; }
static int sq(int x){ return x*x; }
static int root(int a){
    assert(0<=a && a<=1000000);
    int l=0,t=1024;
    while(t>l+1){
        int m=(l+t)/2;
        if(m*m<=a) l=m; else t=m;
    }
    return l;
}
static int low2(int a,int b){ return sq(imax(0,imax(a,-b))); }
static int high2(int a,int b){ return imax(sq(a),sq(b)); }
typedef struct { int a,b; } interval;
typedef struct { interval x,y; } probe;
static probe at(int x,int X,int y,int Y){ return (probe){{x,X},{y,Y}}; }

/* k indexes squared distances in units of 1/10000. field is an upper
   bound on Q[-V]_+, grad a lower bound on Q V'/r on the entire bin. */
static int field[LAST+1],grad[LAST+1];
static void setup(void){
    for(int64_t k=0;k<=LAST;k++){
        int64_t lo=INT64_C(1060911000000000000)/((k+1)*(k+1)*(k+1));
        if(lo>=2*Q && k<7744) continue;  /* zero field, no gradient needed */
        assert(k>0);
        int64_t hi=INT64_C(1060912000000000000)/(k*k*k)+1;
        assert(0<=lo && lo<=hi && hi<2300000);
        int64_t miss=imax(0,imax((int)lo-Q,Q-(int)hi));
        field[k]=imax(0,Q-(int)(miss*miss/Q));
        if(k<7744) continue;
        if(hi>=Q)
            grad[k]=-(int)((120000*hi*(hi-Q)+Q*k-1)/(Q*k));
        else
            grad[k]=(int)(120000*lo*(Q-hi)/(Q*(k+1)));
        assert(-47000000<=grad[k] && grad[k]<=4000000);
    }
}
/* A,B are squared radii in units of 1/1000000. */
static int phi(int A,int B){
    assert(0<=A && A<=B && B<=100000000);
    if(A>=1020000) return field[A/100];
    if(B<=1019000) return field[B/100];
    return Q;
}
static int adjusted(int A,int B,int y,int Y,int mu){
    assert(B>=sq(SEP) && 0<=y && y<=Y && Y<6000 && mu>=0 && mu<=120);
    int a=phi(A,B);
    int g=imin(grad[imax(7744,A/100)],grad[B/100]);
    /* Division truncates toward zero. Subtract Q-1 before dividing
       when negative to get a lower bound on the signed correction. */
    int pen=(int)(((int64_t)g*(g<0?Y:y)*mu-(g<0?Q-1:0))/Q);
    return imax(0,a-pen);
}

/* Sectors are given by a half-angle parameter in [u,v], radius in
   [l,r] and a sign for the horizontal coordinate. Here y is depth. */
typedef struct { int u,v,l,r,side; } sector;
static int sini(int u,int r,int high){
    int den=sq(ARC)+sq(u);
    return (2*ARC*u*r+(high?den-1:0))/den;
}
static int cosi(int u,int r,int high){
    int den=sq(ARC)+sq(u);
    return ((sq(ARC)-sq(u))*r+(high?den-1:0))/den;
}
static probe arc(sector a,int r,int R){
    int s=cosi(a.v,r,0),t=cosi(a.u,R,1);
    return at(a.side>0?s:-t,a.side>0?t:-s,sini(a.u,r,0),sini(a.v,R,1));
}
static int support(sector a,int mu){
    int best=0;
    for(int r=a.l;r<a.r;r++){
        int y=sini(a.u,r,0),Y=sini(a.v,r+1,1);
        best=imax(best,adjusted(sq(r),sq(r+1),y,Y,mu));
    }
    return best;
}
static int too_close(probe a,probe b){
    return high2(a.x.a-b.x.b,a.x.b-b.x.a)+high2(a.y.a-b.y.b,a.y.b-b.y.a)<sq(SEP);
}
/* Only exclude an initial segment in each column. Checking the two
   endpoint radii suffices by convexity along every fixed ray. */
static int block[2][HALF];
static void screen(int idx,sector a,int bottom,int dx,int dy){
    probe L=arc(a,a.l,a.l),R=arc(a,a.r,a.r);
    for(int x=-HALF,i=0;x<HALF;x+=dx,i++){
        int y=bottom;
        for(;y<bottom+WIDTH;y+=dy){
            probe box=at(x,x+dx,y,y+dy);
            if(!too_close(box,L) || !too_close(box,R)) break;
        }
        block[idx][i]=(y-bottom)/dy;
    }
}

/* D is a circular buffer of prefix maxima, by final height bin.
   For the two probes, y denotes height above the observation line. */
static int D[MAXD][NN];
static int scan(int k,const probe *P,int bottom,int band,int dx,int dy,int mu,int cover){
    int base=bottom+band*FIRST,n=WIDTH/dy;
    assert(WIDTH%dy==0 && n<=NN && HALF%dx==0 && dx>=2);
    assert(k==1 || (k==2 && !mu && !cover));
    int gap[NN],frac[NN],yy[2][NN],zz[2][NN],xx[2],ww[2];
    for(int j=0;j<n;j++){
        int y=base+j*dy;
        for(int p=0;p<k;p++){
            yy[p][j]=sq(y+P[p].y.a);
            zz[p][j]=sq(y+dy+P[p].y.b);
        }
        frac[j]=imin(OVERLAP,imin(WIDTH-j*dy,band?(j+1)*dy:WIDTH));
        gap[j]=root(sq(SEP)-sq((j+1)*dy))/dx;
    }
    int past=gap[0]+1;
    assert(past<=MAXD && gap[n-1]>0);
    memset(D,0,past*sizeof(D[0]));
    int ring[NN][NN];
    for(int j=0;j<n;j++)
        for(int m=0;m<n;m++) ring[j][m]=past-gap[abs(j-m)];
    int t=0,ans=0;
    for(int x=-HALF,i=0;x<HALF;x+=dx,i++){
        for(int p=0;p<k;p++){
            xx[p]=low2(x-P[p].x.b,x+dx-P[p].x.a);
            ww[p]=high2(x-P[p].x.b,x+dx-P[p].x.a);
        }
        int *pr=D[t?t-1:past-1],*f=D[t];
        for(int j=0;j<n;j++){
            int a=0,B=ww[0]+zz[0][j];
            if((cover && j<imax(block[0][i],block[1][i])) || (mu && B<sq(SEP))){
                f[j]=pr[j];
                continue;
            }
            if(mu){
                int y=base+j*dy;
                a=adjusted(xx[0]+yy[0][j],B,y,y+dy,mu);
            }else{
                for(int p=0;p<k;p++) a+=phi(xx[p]+yy[p][j],ww[p]+zz[p][j]);
            }
            int b=0;
            for(int m=0;m<n;m++){
                int u=t+ring[j][m];
                if(u>=past) u-=past;
                b=imax(b,D[u][m]);
            }
            int reward=(int)(((int64_t)a*frac[j]+OVERLAP-1)/OVERLAP);
            f[j]=imax(pr[j],b+reward);
            ans=imax(ans,f[j]);
        }
        if(++t==past) t=0;
    }
    return ans;
}
static int one(int g,int band,int dx,int dy,int mu){
    probe p=at(0,0,0,0);
    return scan(1,&p,g,band,dx,dy,mu,0);
}
static int rest(int g,int mu){
    int v=7583;
    for(int i=1;i<7;i++)
        v+=one(g,i,i==1?4:(i==2?10:20),i==1?8:(i==2?10:20),mu);
    return v;
}
static int simple(int g){ return one(g,0,4,10,0)+rest(g,0); }

static void pair_test(void){
    int bottom[201]={0},total[201]={0};
    for(int h=0;h<=200;h+=20){
        bottom[h]=rest(740+h,0);
        total[h]=one(740+h,0,4,10,0)+bottom[h];
    }
    assert(total[0]==3241224 && total[200]==2505586);
    assert(total[0]+total[200]+1005000<=6762180);
    int count=0,worst=0,all=0;
    for(int h=0;h<200;h+=20){
        for(int x=840;x<2000;x+=10){
            if(sq(x+10)+sq(h+20)<sq(SEP)) continue;
            int pair=phi(sq(x)+sq(h),sq(x+10)+sq(h+20))
                    +phi(sq(3990-x),sq(4000-x))+1060;
            int upper=total[0]+total[h]+pair;
            if(upper>6762180){
                probe P[2]={at(-x/2,-x/2,0,0),at(x/2,x/2+10,h,h+20)};
                upper=scan(2,P,740,0,4,10,0,0)+pair+bottom[0]+bottom[h]+8000;
                worst=imax(worst,upper);
                count++;
            }
            all=imax(all,upper);
            assert(upper<=6762180);
        }
    }
    printf("Pair: M(740)=%d M(940)=%d joint=%d max_joint=%d max_all=%d\n",
           total[0],total[200],count,worst,all);
    assert(count==234 && worst==6755680);
}

/* Compressed edges. The argument r is an upper endpoint, in
   thousandths. The multiplier is l/1000. Round the fee down. */
static int fee(int r,int l){
    assert(SEP<=r && r<=1000 && 0<=l && l<=180);
    int64_t t=(int64_t)r*r*r*r/1000000+1;
    return (int)((int64_t)l*32*sq(1000-r)*INT64_C(1000000000)/(t*t));
}
static int charged(int band){
    enum { mu=12, l=15, dx=2, dy=5, ds=5,
           n=WIDTH/dy, past=1000/dx+1, bins=(1000-SEP)/ds };
    int g=840+FIRST*band;
    int moves[n][bins+1],cost[bins+1];
    for(int z=0;z<=bins;z++){
        int r=SEP+z*ds;
        for(int j=0;j<n;j++) moves[j][z]=root(sq(r)-sq((j+1)*dy))/dx;
        cost[z]=z==bins?0:fee(r+ds,l);
    }
    memset(D,0,sizeof(D));
    int t=0,ans=0;
    for(int x=-HALF;x<HALF;x+=dx){
        int *pr=D[t?t-1:past-1],*f=D[t];
        int inside=x>=-1500 && x+dx<=2500;
        for(int j=0;j<n;j++){
            int y=g+j*dy;
            int range=(inside && (!band || j*dy>=OVERLAP))?bins:0;
            int A=low2(x,x+dx)+sq(y),B=high2(x,x+dx)+sq(y+dy);
            if(B<sq(SEP)){ f[j]=pr[j]; continue; }
            int a=adjusted(A,B,y,y+dy,mu);
            a=(int)(((int64_t)a*imin(imin(130,WIDTH-j*dy),band?(j+1)*dy:130)+129)/130);
            if(B<1000000) a-=fee(root(B)+1,3*l);
            int b=0;
            for(int m=0;m<n;m++){
                int e=abs(j-m);
                for(int z=0;z<=range;z++){
                    int u=t-moves[e][z];
                    if(u<0) u+=past;
                    b=imax(b,D[u][m]-(range?cost[z]:0));
                }
            }
            f[j]=imax(pr[j],b+a);
            ans=imax(ans,f[j]);
        }
        if(++t==past) t=0;
    }
    return ans;
}
static void gaps(void){
    int v=one(700,0,3,8,25),t=rest(700,25);
    printf("Single: first=%d rest=%d total=%d\n",v,t,v+t+780*25);
    assert(v+t+780*25<=3370000);
    int a=simple(840),b=simple(1090);
    assert(a==2735025 && b==1680393);
    printf("Triple: M(840)=%d M(1090)=%d\n",a,b);
    v=charged(0);
    int second=charged(1);
    t=7583;
    for(int i=2;i<7;i++) t+=one(840,i,i==2?5:10,i==2?8:10,12);
    /* Each YY edge can be used once per scan across both bands.
       Restore 3*gamma*C in total, hence gamma*C per observer. */
    int avg=v+second+t+440*12+2572*15;
    printf("Triple: first=%d second=%d rest=%d average=%d\n",v,second,t,avg);
    assert(avg==2684263 && 3*avg+2084000<=3*3381590-1000);
    pair_test();
}

/* The total span test. A failed upper bound triggers subdivision.
   A leaf can pass only by geometric exclusion or a strict score test. */
static int hit[7],worst[7];
static int summit(sector a,sector b,int dx,int dy,int mu){
    static int tails[121];
    assert(mu>=0 && mu<=120);
    if(!tails[mu]) tails[mu]=rest(1100,mu);
    screen(0,a,1100,dx,dy);
    screen(1,b,1100,dx,dy);
    probe p=at(0,0,0,0);
    return scan(1,&p,1100,0,dx,dy,mu,1)+tails[mu]
           +support(a,mu)+support(b,mu)+10400+140*mu;
}
static void visit(sector a,sector b,int level){
    if(a.v<b.u) return;
    if(too_close(arc(a,a.l,a.r),arc(b,b.l,b.r))){
        hit[0]++;
        return;
    }
    int order[]={0,60,40,80,20,100,120,50,70,90,30};
    int dx=level<4?8:4,dy=level<4?20:(level==6?8:10);
    for(int i=0;i<(level<4?7:11);i++){
        int v=summit(a,b,dx,dy,order[i]);
        if(v<3380000){
            hit[level]++;
            worst[level]=imax(worst[level],v);
            return;
        }
    }
    assert(level<6);
    sector p=a,q=b;
    if(level==3 || level==5){
        p.r=a.l=level==3?1010:(a.l+a.r)/2;
        q.r=b.l=level==3?1010:(b.l+b.r)/2;
    }else{
        p.v=a.u=(a.u+a.v)/2;
        q.v=b.u=(b.u+b.v)/2;
    }
    visit(p,q,level+1);
    visit(p,b,level+1);
    visit(a,q,level+1);
    visit(a,b,level+1);
}
static void span(void){
    int v=simple(1100);
    printf("Span: M(1100)=%d\n",v);
    assert(v==1626702);
    for(int m=0;m<ARC;m+=16){
        for(int n=0;n<=m;n+=16) for(int z=-1;z<=1;z+=2){
            sector a={m,m+16,940,1150,1},b={n,n+16,940,1150,z};
            visit(a,b,1);
        }
    }
    int expected[]={136,144,24,55,567,78,60};
    for(int i=0;i<=6;i++){
        printf("Level %d: leaves=%d max=%d\n",i,hit[i],worst[i]);
        assert(hit[i]==expected[i] && worst[i]<3380000);
    }
}
int main(void){
    setup();
    gaps();
    fflush(stdout);
    span();
    puts("Part XXII integer recurrences passed.");
    return 0;
}
