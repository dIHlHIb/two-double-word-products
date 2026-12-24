/* Exhaustive search over both high words at one precision, written
   separately from grid.c. Usage: exhaust p [extra]
   High words run through all of [1,2). Low words are zero or have
   magnitude in [u/2^(1+extra), u]. Integers count units of g^2/4^extra.
   Smaller nonzero lows are not covered here; for p >= 8 the proof
   handles them. p=6 takes seconds, p=7 minutes, p=8 up to an hour. */
#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef __int128 W;
typedef unsigned __int128 UW;
static int p;

static int length(UW v) {
    const uint64_t top = (uint64_t)(v >> 64);
    if (top) return 128-__builtin_clzll(top);
    return (uint64_t)v ? 64-__builtin_clzll((uint64_t)v) : 0;
}
static W rn(W s) {
    const UW v = s < 0 ? -(UW)s : (UW)s;
    const int k = length(v)-p;
    if (k <= 0) return s;
    const UW half = (UW)1 << (k-1), rest = v & (((UW)1 << k)-1);
    UW q = v >> k;
    q += rest > half || (rest == half && (q & 1));
    q <<= k;
    return s < 0 ? -(W)q : (W)q;
}
/* Sign of a/b - c/d for a,c >= 0 and b,d > 0, by continued fractions. */
static int compare(W a, W b, W c, W d) {
    for (int sign = 1;; sign = -sign) {
        const W q = a/b, r = c/d;
        if (q != r) return q > r ? sign : -sign;
        a -= q*b;
        c -= r*d;
        if (!a || !c) return sign*((a != 0)-(c != 0));
        W t = a; a = b; b = t;
        t = c; c = d; d = t;
    }
}

int main(int argc, char **argv) {
    p = argc > 1 ? atoi(argv[1]) : 6;
    const int extra = argc > 2 ? atoi(argv[2]) : 1;
    assert(p >= 3 && p <= 10 && extra >= 0 && extra <= 4);
    const long n = 1L << p;
    const W unit = (W)n << extra;          /* u in units of g/2^extra */
    long *low = malloc(sizeof(long)*(size_t)(n*(extra+1)+3));
    assert(low);
    int m = 0;
    low[m++] = 0;
    for (int b = 0; b <= extra; b++)
        for (long i = n/2; i < n; i++) {
            low[m++] = i << (extra-b);
            low[m++] = -(i << (extra-b));
        }
    low[m++] = (long)unit;
    low[m++] = -(long)unit;
    for (int alg = 0; alg < 2; alg++) {
        W num = 0, den = 1;
        long long hits = 0, total = 0;
        long at[4] = {0};
        for (long X = n; X < 2*n; X += 2) for (long Y = n; Y < 2*n; Y += 2) {
            const W x = X*unit, y = Y*unit, h = rn(x*y), e = x*y-h;
            for (int i = 0; i < m; i++) {
                const W a = low[i], ay = a*y, v = rn(ay);
                if (rn(x+a) != x) continue;
                for (int k = 0; k < m; k++) {
                    const W b = low[k];
                    if (rn(y+b) != y) continue;
                    const W j = alg ? rn(ay+rn(x*b+rn(a*b))) : rn(rn(x*b)+v);
                    const W w = rn(e+j), z = rn(h+w), f = rn(w-rn(z-h));
                    const W exact = (x+a)*(y+b);
                    const W err = z+f > exact ? z+f-exact : exact-z-f;
                    const int c = compare(err, exact, num, den);
                    total++;
                    if (c > 0) {
                        num = err; den = exact; hits = 0;
                        at[0] = X-n; at[1] = low[i]; at[2] = Y-n; at[3] = low[k];
                    }
                    if (c >= 0) hits++;
                }
            }
        }
        /* The closed forms of Theorem 1, numerators and denominators
           multiplied by n^4. The coefficient is n^2*err/exact. */
        const W N = n, top = alg ? 4*N*N-15*N+6 : 5*N*N-8*N+1;
        const W bottom = alg ? (N*N+3*N-3)*(N*N+3*N-2)
                             : (N*N+3*N-1)*(N*N+5*N-1);
        const int same = compare(num, den, top, bottom) == 0;
        printf("p=%d %s: %lld pairs, maximum %.13f, %lld maximizers, "
               "H=%ld a=%.4gg K=%ld b=%.4gg, closed form %s\n",
               p, alg ? "DWTimesDW3" : "DWTimesDW1", total,
               (double)num/(double)den*(double)n*(double)n, hits,
               at[0], (double)at[1]/(1 << extra), at[2],
               (double)at[3]/(1 << extra), same ? "equal" : "different");
        if (p >= 6) assert(same && hits == 2-alg);
    }
    free(low);
    return 0;
}
