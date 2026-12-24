/* Compare each binary64 intermediate with the rational traces.
   Requires binary64, default ties to even and no implicit contractions.
   In the two other modes only exact half-way cases are adjusted. */
#include <assert.h>
#include <float.h>
#include <math.h>
#include <stdio.h>
#include <string.h>

static int mode;

static double midpoint(double s, double err) {
    if (!mode || err == 0) return s;
    const double alt = nextafter(s, copysign(INFINITY, err));
    if (alt - s != 2*err) return s;
    return (fabs(alt) > fabs(s)) == (mode > 0) ? alt : s;
}
static double plus(double a, double b) {
    const double s = a+b;
    if (!mode) return s;
    const double t = s-a;
    return midpoint(s, (a-(s-t))+(b-t));
}
static double times(double a, double b) {
    const double s = a*b;
    return mode ? midpoint(s, fma(a,b,-s)) : s;
}

int main(void) {
    assert(FLT_RADIX==2 && DBL_MANT_DIG==53 && FLT_EVAL_METHOD==0);
    char id[40];
    int rows = 0, count[5]={0};
    while (scanf("%39s", id)==1) {
        double z[13];
        for (int i=0;i<13;i++) assert(scanf("%la", &z[i])==1);
        int first = strstr(id,"1") != NULL;
        mode = !strncmp(id,"zero",4) ? -1 : !strncmp(id,"away",4);
        count[mode<0?0:mode?1:first?2:id[0]=='s'?3:4]++;
        double x=z[0],a=z[1],y=z[2],b=z[3];
        assert(plus(x,a)==x && plus(y,b)==y);
        double h=times(x,y), e=fma(x,y,-h);
        assert(first || !mode);
        double t=first?times(a,y):times(a,b);
        double q=first?times(x,b):fma(x,b,t);
        double j=first?plus(t,q):fma(a,y,q);
        double w=plus(e,j), hi=plus(h,w), d=plus(hi,-h), lo=plus(w,-d);
        const double v[]={h,e,t,q,j,w,hi,d,lo};
        for (int k=0;k<9;k++) {
            if (z[4+k]!=v[k]) {
                fprintf(stderr,"%s, step %d expected %a got %a\n",id,k,z[4+k],v[k]);
                return 1;
            }
        }
        rows++;
    }
    assert(feof(stdin) && rows==100);
    for (int i=0;i<5;i++) assert(count[i]==20);
    printf("binary64: %d traces, %d intermediate results agree\n",rows,rows*9);
    return 0;
}
