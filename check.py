"""Independent dyadic-rational replay of the paper and earlier examples."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import csv
import sys
from decimal import Decimal, localcontext


def rn(z, p, mode):
    if z < 0:
        return -rn(-z, p, mode)
    if not z:
        return F(0)
    d = z.numerator.bit_length() - z.denominator.bit_length()
    e = d - (z < F(2)**d)
    step = F(2)**(e+1-p)
    a, b = divmod(z, step)
    up = 2*b > step or (2*b == step and
                         (mode == "away" or (mode == "even" and a % 2)))
    return (a+int(up))*step


def replay(kernel, p, mode, xy):
    n = 1 << p
    x, a, y, b = xy
    def r(z):
        return rn(z, p, mode)
    assert all(r(z) == z for z in xy) and r(x+a) == x and r(y+b) == y
    h = r(x*y)
    e = r(x*y-h)
    assert h+e == x*y
    if kernel == 1:
        t = r(a*y)
        q = r(x*b)
        j = r(t+q)
    else:
        assert kernel == 3
        t = r(a*b)
        q = r(x*b+t)
        j = r(a*y+q)
    w = r(e+j)
    z = r(h+w)
    d = r(z-h)
    f = r(w-d)
    assert abs(h) >= abs(w) and z+f == h+w
    exact = (x+a)*(y+b)
    c = abs((z+f-exact)/exact)*n*n
    return c, (x,a,y,b,h,e,t,q,j,w,z,d,f)


def parameters(kind, p):
    n = 1 << p
    if kind == "even1":
        return 1, "even", 2, 4, 1, 1, 1
    if kind == "even3":
        return 3, "even", 2, 2, 3, 2, 1
    if kind == "zero1":
        k = 2*(isqrt(n//8-1)+1)
        return 1, "zero", 2, k, k+4, 1, 1
    if kind == "away1":
        h, k = 2*isqrt(n), 2*isqrt(n//8)-6
        return 1, "away", h, k, k+5, h-5, -1
    assert kind == "square3"
    h = isqrt(n)
    h -= (h-2) % 4
    L = isqrt(h*h//2)+1
    l = (L*n+h-1)//h
    l += (-L-l) % 4
    return 3, "even", h, h, n-l, n-l, 1


def family(kind, p):
    n = 1 << p
    u = F(1, n)
    g = u*u
    kernel, mode, h, k, a, b, s = parameters(kind, p)
    xy = (1+h*u, s*(n-a)*g, 1+k*u, s*(n-b)*g)
    c, trace = replay(kernel, p, mode, xy)
    x, al, y, bl, hi, e, t, q, j, w, z, d, f = trace
    P = (x+al)*(y+bl)
    if kind == "even1":
        assert (q/g,t/g,j/g,w/g) == (n,n+2,2*n,2*n+8)
        assert c*P == 5-8*u+g
    elif kind == "even3":
        assert (q/g,j/g,w/g) == (n,2*n-2,2*n)
        assert c*P == 4-15*u+6*g
    elif kind == "zero1":
        assert (e/g,q/g,t/g,j/g,(w-e-j)/g) == (2*k,n,n-5,2*n-6,-2)
    elif kind == "away1":
        assert (e/g,q/g,t/g,j/g,(w-e-j)/g) == (h*k-2*n,-n-2,-n+5,-2*n+2,-2)
    else:
        l = n-a
        L = isqrt(h*h//2)+1
        assert e/g == h*h and q/g == l+L+1 and j == 2*q and w-e-j == 2*g
        assert c < F(7,2)
    return c, trace


def controls():
    with open(Path(__file__).with_name("controls.csv")) as fp:
        for row in list(csv.reader(fp))[1:]:
            src, kernel, p, mode, *data, target = row
            xy = [F(int(a), 2**int(b)) for a,b in zip(data[::2],data[1::2])]
            c, _ = replay(int(kernel),int(p),mode,xy)
            print(src, kernel, p, mode, target, f"{float(c):.13f}")
            assert abs(c-F(target)) < F(1,10**len(target.split(".")[1]))


KINDS = ("even1", "even3", "zero1", "away1", "square3")


def main():
    controls()
    print("p", *KINDS, "(rounded for display)")
    for p in range(8,401):
        row = []
        for i, name in enumerate(KINDS):
            if i >= 2 and p < 12:
                continue
            c, v = family(name, p)
            if i < 3 and p in (53,113):
                assert c > (5,4,F(11,2))[i] - F(1,100 if p == 53 else 10000)
            if p in (24,53,113):
                bound = (5,4,F(11,2),F(11,2),F(7,2))[i]
                gap = bound-c
                assert gap > 0
                with localcontext() as ctx:
                    ctx.prec = 21
                    print(p,name,"gap", Decimal(gap.numerator)/gap.denominator)
            row.append(f"{float(c):.13f}")
        if p in (8,11,12,16,24,32,53,64,113,400):
            print(p, *row)


if __name__ == "__main__":
    if sys.argv[1:] == ["--native"]:
        for kind in KINDS:
            c, v = family(kind, 53)
            spec, mode = parameters(kind, 53)[:2]
            for i,j in ((0,0),(200,-200),(-400,-300),(325,412),(-380,275)):
                for left in (1,-1):
                    for right in (1,-1):
                        xy = [s*F(2)**k*z for s,k,z in
                              zip([left]*2+[right]*2, [i,i,j,j], v)]
                        c2, w = replay(spec,53,mode,xy)
                        assert c2 == c
                        assert all(F(float(z)) == z for z in w)
                        print(kind, *(float(z).hex() for z in w))
    else:
        assert len(sys.argv)==1 and __debug__
        main()
