/* Finite, exact tests. Integers are in units of 1/D, products in
   units of 1/D^2. The proof handles lows outside these finite grids. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef long long I;
typedef __int128 W;
static int p;
static I n, D, total;
static I round_bits(I x, int rule) {
    if (x < 0) return -round_bits(-x,rule);
    if (x < n) return x;
    int bits = 64-__builtin_clzll((unsigned long long)x)-p;
    I a=x>>bits, r=x-(a<<bits), step=1LL<<bits;
    int up=2*r>step || (2*r==step && (rule>0 || (!rule && (a&1))));
    return (a+up)<<bits;
}
static inline I rn(I x) { return round_bits(x,0); }
typedef struct { I num, den, count; } Best;
static Best best[2];
static void test(I h, I a, I k, I b, int extra) {
    I x=(n+h)*(D/n), y=(n+k)*(D/n);
    I X=x*D,Y=y*D,A=a*D,B=b*D;
    assert(rn(X+A)==X && rn(Y+B)==Y);
    I exact=(x+a)*(y+b);
    I hi=rn(x*y), e=x*y-hi;
    I xb=x*b, ay=a*y, ab=a*b;
    assert(rn(e)==e);
    I j[2]={rn(rn(xb)+rn(ay)),rn(ay+rn(xb+rn(ab)))};
    for (int alg=0;alg<2;alg++) {
        I w=rn(e+j[alg]), z=rn(hi+w), lo=rn(w-rn(z-hi));
        assert(hi+w==z+lo);
        I err=llabs(z+lo-exact);
        W lhs=(W)err*n*n;
        if (p>=6) assert(lhs < (5-alg)*(W)exact);
        if (p>=8) {
            I num=alg?4*n*n-15*n+6:5*n*n-8*n+1;
            I den=alg?(n*n+3*n-3)*(n*n+3*n-2):(n*n+3*n-1)*(n*n+5*n-1);
            W d=(W)err*den-(W)num*exact;
            I step=D/(n*n);
            I aa=a/step,bb=b/step;
            int hit=a%step==0 && b%step==0 && (alg?(h==2 && k==2 && aa==n-3 && bb==n-2):
                        (h+k==6 && h>0 && k>0 && aa==n-1 && bb==n-1));
            assert(d<=0 && (d==0)==hit);
            if (alg && h==k && a==b) assert(2*lhs<7*(W)exact);
        }
        Best *v=best+alg;
        W d=(W)err*v->den-(W)exact*v->num;
        if (d>0) *v=(Best){err,exact,0};
        if (d>=0) v->count++;
    }
    if (extra) {
        for (int rule=-1;rule<=1;rule+=2) {
            if (round_bits(X+A,rule)!=X || round_bits(Y+B,rule)!=Y) continue;
            I s=round_bits(x*y,rule),r=x*y-s;
            I t=round_bits(round_bits(xb,rule)+round_bits(ay,rule),rule);
            I value=s+round_bits(r+t,rule);
            assert((W)2*n*n*llabs(value-exact)<11*(W)exact);
        }
    }
    total++;
}
typedef struct {I h,l;} Pair;
static Pair pairs[5000];
static void run(int bits, int local) {
    p=bits; n=1LL<<p;
    /* For p=3..5 the dyadic low grid reaches u^3.
       For larger p use steps of u^2. */
    D=n*n*(local?1:n);
    int count=0;
    for (I h=0;h<=(local?12:n-2);h+=2) {
        for (I l=-D/n;l<=D/n;l++) {
            if (local && llabs(l)<n-52 && llabs(l)>1 &&
                llabs(llabs(l)-n/2)>1) continue;
            if (rn(l)!=l || rn(D+h*(D/n)+l)!=D+h*(D/n)) continue;
            assert(count<5000);
            pairs[count++]=(Pair){h,l};
        }
    }
    total=0;
    best[0]=best[1]=(Best){0,1,0};
    for (int i=0;i<count;i++) for (int k=0;k<count;k++) {
        if (local && pairs[i].h+pairs[k].h>12) continue;
        test(pairs[i].h,pairs[i].l,pairs[k].h,pairs[k].l,local);
    }
    if (local) { assert(best[0].count==2); assert(best[1].count==1); }
    printf("p=%d %s %lld ordered pairs",p,local?"local":"step u^3",total);
    for (int i=0;i<2;i++)
        printf("  %.10f (%lld)",(double)best[i].num*n*n/best[i].den,best[i].count);
    puts("");
}
int main(void) {
    for (int i=3;i<=5;i++) run(i,0);
    for (int i=8;i<=12;i++) run(i,1);
    p=8; n=1LL<<p; D=n*n*n; total=0;
    for (I h=0;h<n;h+=2) for (I l=-n*n;l<=n*n;l++) {
        if (rn(l)==l && rn(D+h*n*n+l)==D+h*n*n)
            test(h,l,h,l,0);
    }
    printf("p=8 equal inputs, step u^3: %lld\n",total);
    return 0;
}
