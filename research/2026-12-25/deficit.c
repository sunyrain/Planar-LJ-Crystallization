/* Period four. Parts XXVII and XXVIII.
   With "rim", check the four-edge rim at deficit seven.
   With "low" (optionally followed by an index), check deficits >= 8
   under the small-weight hypothesis. Otherwise reproduce Part XXVII.
   Compile as C11 with assertions enabled. Omit arguments for the full
   calculation, or use one index in 0..31 for its horizontal subinterval.

   Coordinates have scale 10000. Scores have scale 1000000. For costs
   and the cross field, k is the integer part of 10000 times r^2. */
#ifdef NDEBUG
#error "Assertions are required."
#endif
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef int64_t I;
enum { T=10000, P=40000, cut=17161, stop=240000, peak=11236 };
typedef struct { int a,b; } interval;
typedef struct { interval x[7],h[7]; } box;
static int field[stop], weight[cut], rise[8550];
static int low_weight;
static I visits, drops, accepted[8], splits, extensions;

static int mx(int x,int y) { return x>y ? x:y; }
static int mn(int x,int y) { return x<y ? x:y; }
static I sq(I x) { return x*x; }
static int root(I a) {
    int l=0,h=1000000;
    while (h-l>1) {
        int m=(l+h)/2;
        if (sq(m)<=a) l=m;
        else h=m;
    }
    assert(sq(l)<=a && sq(h)>a);
    return l;
}
static int cost(int k,int c) {
    I d=mx(0,mx(root(k*1000000LL)-100000,99999-root((k+1)*1000000LL)));
    return (int)((c*d*d*100000000/sq(k+1))*10000/sq(k+1));
}
static void setup(void) {
    for (int k=7310;k<stop;k++) {
        I low=1060911000000000000LL/((k+1)*sq(k+1));
        I high=1+1060912000000000000LL/(k*sq(k));
        I loss=mx(abs((int)low-1000000),abs((int)high-1000000));
        int p=999999-(int)(sq(loss)/1000000);
        if (k<cut) {
            p+=cost(k,36)-445000;
            weight[k]=cost(k,k<8649 ? 32:36);
        }
        field[k]=mx(p,0);
    }
    /* Minorants with one maximum for psi and one minimum for w. */
    for (int k=peak-1;k>=7310;k--) field[k]=mn(field[k],field[k+1]);
    for (int k=peak+1;k<stop;k++) field[k]=mn(field[k],field[k-1]);
    for (int k=7745;k<T;k++) weight[k]=mn(weight[k],weight[k-1]);
    for (int k=cut-2;k>T;k--) weight[k]=mn(weight[k],weight[k+1]);
    for (int k=0;k<8550;k++) rise[k]=1+root(sq(8550)-sq(k));
}
/* Range of distance to P Z. */
static interval arc(int l,int u) {
    assert(l<=u && l>=-3*P);
    int w=u-l;
    if (w>=P) return (interval){0,P/2};
    int x=(l+3*P)%P,y=(x+w)%P;
    int a=mn(x,P-x),b=mn(y,P-y);
    return (interval){x+w>=P ? 0 : mn(a,b),
                      (x<=P/2 && x+w>=P/2) || x+w>=P+P/2 ? P/2 : mx(a,b)};
}
/* Return a lower bound for U, or -1 for an impossible box. */
static int edges(box B,int n) {
    int w=0;
    for (int i=1;i<n;i++) for (int j=0;j<i;j++) {
        interval g=arc(B.x[i].a-B.x[j].b,B.x[i].b-B.x[j].a);
        int l=(int)((sq(g.a)+sq(mx(0,B.h[i].a-B.h[j].b)))/T);
        I r=sq(g.b)+sq(B.h[i].b-B.h[j].a);
        if (r<=sq(low_weight?9450:9160)) return -1;
        int u=(int)(r/T);
        if (u<T) w+=weight[u];
        if (l>T && u<cut) w+=weight[l];
    }
    return w>=(low_weight?130000:443000) ? -1:w;
}
/* For each of three pairs, check whether witnesses can both be visible.
   Otherwise an unlisted orbit is needed above a prescribed depth. */
static int next_depth(box B,int n,int cap) {
    int limit=cap+1;
    for (int i=0;i<3;i++) for (int j=i+1;j<3;j++) {
        int ok=0;
        for (int a=0;a<n;a++) if (a!=i && a!=j)
        for (int b=a;b<n;b++) if (b!=i && b!=j) {
            interval d=arc(B.x[a].a+B.x[b].a-B.x[i].b-B.x[j].b,
                           B.x[a].b+B.x[b].b-B.x[i].a-B.x[j].a);
            int y=mx(0,mx(B.h[a].a+B.h[b].a-B.h[i].b-B.h[j].b,
                          B.h[i].a+B.h[j].a-B.h[a].b-B.h[b].b));
            if (sq(d.a)+sq(y)<sq(8550)) ok=1;
        }
        if (!ok) limit=mn(limit,8550+B.h[i].b+B.h[j].b-B.h[3-i-j].a);
    }
    return limit;
}
/* mirror=0 uses q-X, mirror=1 uses vertical reversal and a translation. */
static int placement(box B,int n,int w,int mirror,int t) {
    int z=mx(0,8550-B.h[n-1].a);
    int far[49],lo[49],hi[49],a[49],b[49],c[49],k=0;
    for (int i=0;i<n;i++) for (int j=mirror?0:i;j<n;j++) {
        interval d=arc(t-B.x[i].b+(mirror?B.x[j].a:-B.x[j].b),
                       t-B.x[i].a+(mirror?B.x[j].b:-B.x[j].a));
        far[k]=(int)sq(P-d.a);
        lo[k]=(int)sq(d.a);
        hi[k]=(int)sq(d.b);
        a[k]=B.h[i].a+B.h[j].a;
        b[k]=B.h[i].b+B.h[j].b;
        if (d.a<8550) z=mx(z,rise[d.a]-a[k]);
        c[k++]=(mirror||i==j)?1:2;
    }
    for (int y=z;y<=z+2000;y+=1000) {
        int val=2*w;
        for (int i=0;i<k;i++) {
            int l=(int)((lo[i]+sq(y+a[i]))/T);
            int u=(int)((hi[i]+sq(y+b[i]))/T);
            assert(l>=7310 && l<=u);
            if (u<stop) val+=c[i]*mn(field[l],field[u]);
            int f=(int)((far[i]+sq(y+b[i]))/T);
            if (f<stop) val+=c[i]*field[f];
        }
        if (val>=(low_weight?3223000:3191010)) return 1;
    }
    return 0;
}
static int phi(int k) {
    if (k<=10200) return 1000000;
    I z=mn(1000000,1+(int)(1060912000000000000LL/(k*sq(k))));
    return (int)(z*(2000000-z)/1000000+1);
}
/* Upper bound for attraction of the other listed orbits to orbit j. */
static int listed(box B,int n,int j,int fine) {
    int total=0;
    for (int i=0;i<n;i++) if (i!=j) {
        interval d=arc(B.x[i].a-B.x[j].b,B.x[i].b-B.x[j].a);
        int h=mx(0,mx(B.h[i].a-B.h[j].b,B.h[j].a-B.h[i].b));
        int l=(int)((sq(h)+sq(d.a))/T);
        int v=(int)((sq(h)+sq(P-d.b))/T);
        if (fine) total+=mn(1005000,phi(l)+phi(v)+1060);
        else {
            l=mx(l,T);
            I q=2122000000000000000LL;
            total+=mn(1005000,(int)(q/(l*sq(l))+q/(v*sq(v))+1062));
        }
    }
    return total;
}
/* Modes 0--2 belong to Part XXVII. Use mode 0 for the new cover. */
static void cover(box B,int n,int mode) {
    visits++;
    for (int i=2;i<n;i++) B.h[i].a=mx(B.h[i].a,B.h[i-1].a);
    for (int i=n-2;i>0;i--) B.h[i].b=mn(B.h[i].b,B.h[i+1].b);
    B.h[2].b=mn(B.h[2].b,(8550+B.h[1].b+1)/2);
    B.h[1].a=mx(B.h[1].a,2*B.h[2].a-8550);
    for (int i=1;i<n;i++) if (B.h[i].a>B.h[i].b) { drops++; return; }
    int w=edges(B,n);
    if (w<0) { drops++; return; }
    int cap=low_weight?16500:(mode==0 ? 12100:15000);
    int limit=next_depth(B,n,cap);
    if (B.h[n-1].a>=limit) { drops++; return; }
    int at=0,width=0;
    for (int i=1;i<n;i++) for (int j=0;j<2;j++) {
        interval v=j?B.h[i]:B.x[i];
        if (v.b-v.a>width) { width=v.b-v.a; at=2*i+j; }
    }
    if (width<=(n<=4?6000:(mode==2?8000:1500))) {
        int step=width<=700?625:(mode==2 && width>1800 ? 5000:2500);
        for (int d=5000;d>=step;d/=2) for (int m=0;m<2;m++)
        for (int t=d==5000?0:d;t<=(m?20000:39999);t+=d==5000?d:2*d)
            if (placement(B,n,w,m,t)) { accepted[n]++; return; }
    }
    if (n==3 && width<=1500) {
        extensions++;
        cover(B,4,mode);
        return;
    }
    if (n>=4 && n<(mode==2?6:7) && width<=(low_weight?550:(mode==2?400:650))) {
        for (int j=0;j<((low_weight||mode==1)?n:3);j++) {
            int p=listed(B,n,j,low_weight||mode==2);
            if (p<(low_weight?2270000:1750000)) limit=mn(limit,11000+B.h[j].b);
            else if (mode==2 && p<2050000) limit=mn(limit,11600+B.h[j].b);
        }
        if (limit<=cap) {
            B.x[n]=(interval){0,P};
            B.h[n]=(interval){B.h[n-1].a,limit};
            extensions++;
            cover(B,n+1,mode);
            return;
        }
    }
    if (width<=1) {
        for (int i=1;i<n;i++)
            fprintf(stderr,"[%d,%d] [%d,%d]\n",B.x[i].a,B.x[i].b,B.h[i].a,B.h[i].b);
        exit(EXIT_FAILURE);
    }
    splits++;
    box C=B;
    interval *l=(at%2?B.h:B.x)+at/2,*r=(at%2?C.h:C.x)+at/2;
    l->b=r->a=(l->a+l->b)/2;
    cover(B,n,mode);
    cover(C,n,mode);
}
static void part(int j) {
    box B={{{0,0},{0,20000},{0,40000},{0,40000}},
           {{0,0},{0,7000},{0,7775},{0,11000}}};
    B.x[1]=(interval){625*j,625*(j+1)};
    if (low_weight || j<20 || j>22) { cover(B,3,0); return; }
    for (int k=0;k<8;k++) {
        box C=B;
        C.x[2]=(interval){5000*k,5000*(k+1)};
        if (j==20 || k!=5) cover(C,3,1);
        else for (int m=0;m<4;m++) {
            C.h[1]=(interval){1750*m,1750*(m+1)};
            cover(C,3,2);
        }
    }
}
/* The four-edge rim. Coordinates now follow cyclic order. */
static int passes(box B,int w,int t,int level) {
    int z=4000;
    int far[10],lo[10],hi[10],a[10],b[10],c[10],k=0;
    for (int i=0;i<4;i++) for (int j=i;j<4;j++) {
        interval d=arc(t-B.x[i].b-B.x[j].b,t-B.x[i].a-B.x[j].a);
        lo[k]=(int)sq(d.a);
        far[k]=(int)sq(P-d.a);
        hi[k]=(int)sq(d.b);
        a[k]=B.h[i].a+B.h[j].a;
        b[k]=B.h[i].b+B.h[j].b;
        if (d.a<8550) z=mx(z,rise[d.a]-a[k]);
        c[k++]=i==j?1:2;
    }
    for (int y=z;y<=z+2000;y+=level?500:1000) {
        int val=2*w;
        for (int i=0;i<k;i++) {
            int l=(int)((lo[i]+sq(y+a[i]))/T);
            int u=(int)((hi[i]+sq(y+b[i]))/T);
            assert(l>=7310 && l<=u && u<stop);
            int v=(int)((far[i]+sq(y+b[i]))/T);
            assert(v<stop);
            val+=c[i]*(mn(field[l],field[u])+field[v]);
        }
        if (val>=4200000) return 1;
    }
    return 0;
}
static void rim_cover(box B) {
    visits++;
    if(B.h[1].a>B.h[3].b){drops++;return;}
    int w=0;
    for (int i=0;i<4;i++){
        int j=(i+1)%4;
        int v=mx(0,mx(B.h[i].a-B.h[j].b,B.h[j].a-B.h[i].b));
        int u=mx(B.h[i].b-B.h[j].a,B.h[j].b-B.h[i].a);
        int x=B.x[j].a-B.x[i].b+(j==0?P:0);
        int X=B.x[j].b-B.x[i].a+(j==0?P:0);
        I r=sq(x)+sq(v),R=sq(X)+sq(u);
        if (r>=sq(10830)||R<=sq(9450)) {drops++;return;}
        if (R<T*T) w+=weight[R/T];
        if (r>T*T) w+=weight[r/T];
    }
    if (w>=130000){drops++;return;}
    int at=0,width=0;
    for (int i=1;i<4;i++) for (int j=0;j<2;j++) {
        interval v=j?B.h[i]:B.x[i];
        if (v.b-v.a>width) { width=v.b-v.a; at=2*i+j; }
    }
    for(int m=5000;m>=(width>750?5000:625);m/=2)
      for (int t=m;t<P;t+=2*m)
         if(passes(B,w,t,width<=750)){accepted[4]++;return;}
    if (width<=1) {
        for (int i=1;i<4;i++)
            fprintf(stderr,"[%d,%d] [%d,%d]\n",B.x[i].a,B.x[i].b,B.h[i].a,B.h[i].b);
        exit(EXIT_FAILURE);
    }
    splits++;
    box C=B;
    interval *l=(at%2?B.h:B.x)+at/2,*r=(at%2?C.h:C.x)+at/2;
    l->b=r->a=(l->a+l->b)/2;
    rim_cover(B);
    rim_cover(C);
}
static int rim(void) {
    box B={{{0,0},{8560,10830},{18820,21180},{29170,31440}},
           {{0,0},{0,5400},{0,5400},{0,5400}}};
    rim_cover(B);
    assert(visits==drops+accepted[4]+splits && visits==2*splits+1 && !extensions);
    printf("%lld %lld %lld %lld\n",(long long)visits,(long long)drops,(long long)accepted[4],(long long)splits);
    return 0;
}

int main(int argc,char **argv) {
    setup();
    if (argc==2 && !strcmp(argv[1],"rim")) return rim();
    if (argc>=2 && !strcmp(argv[1],"low")) { low_weight=1; argc--; argv++; }
    int first=0,last=31;
    if (argc==2) { first=last=atoi(argv[1]); assert(0<=first && last<32); }
    else assert(argc==1);
    for (int i=first;i<=last;i++) part(i);
    printf("%d %d %lld %lld %lld %lld",first,last,(long long)visits,
           (long long)drops,(long long)splits,(long long)extensions);
    I total=drops+splits+extensions;
    for (int i=3;i<=7;i++) {
        printf(" %lld",(long long)accepted[i]);
        total+=accepted[i];
    }
    assert(visits==total);
    puts("");
    return 0;
}
