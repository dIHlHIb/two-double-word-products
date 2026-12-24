"""Reproducible adversarial samples, including lows below u^3."""
from fractions import Fraction as F
from math import isqrt
from random import Random
from check import replay, rn

rng=Random(35711)
count=0
for p in (8,9,11,12,24,53,113):
    n=1<<p
    u=F(1,n)
    g=u*u
    root=2*isqrt(n*n//2)
    highs=[n,n+2,n+4,n+6,n+8,2*n-2,2*n-4]
    highs += [root+2*i for i in range(-3,5)]
    lows=[F(0),u,u/2,u/2-g/2,u/2+g,u/4,g,g/2,g/n,g/(n**4),
          g/(1<<1500),F(isqrt(n*n//2))*g]
    lows += [u-i*g for i in range(1,11)]
    best1=(5-8*u+g)/((1+3*u-g)*(1+5*u-g))
    best3=(4-15*u+6*g)/((1+3*u-3*g)*(1+3*u-2*g))
    w1=(1+2*u,u-g,1+4*u,u-g)
    w3=(1+2*u,u-3*g,1+2*u,u-2*g)
    def sample(x,a,y,b):
        global count
        for mode in ("even","zero","away"):
            if rn(x+a,p,mode)!=x or rn(y+b,p,mode)!=y:
                continue
            data=(x,a,y,b)
            c,_=replay(1,p,mode,data)
            count+=1
            assert c<F(11,2)
            if mode!="even":
                if c>F(21,4):
                    assert (F(11,2)-c)**2 > 3*u/16
                continue
            assert c<=best1 and (c==best1)==(data in (w1,w1[2:]+w1[:2]))
            d,_=replay(3,p,mode,data)
            count+=1
            assert d<=best3 and (d==best3)==(data==w3)
            if x==y and a==b:
                assert d<F(7,2)
    sample(*w1)
    sample(*w3)
    for i in range(225):
        x=rng.choice(highs)*u
        if i%3==0:
            y=rng.choice(highs)*u
        elif i%3==1:
            # Bracket xy=2 from both sides.
            k=2*int(n/x)+rng.choice((-2,0,2))
            y=max(n,min(2*n-2,k))*u
        else:
            y=2*rng.randrange(n//2,n)*u
        a=rng.choice(lows)*rng.choice([-1,1])
        b=rng.choice(lows)*rng.choice([-1,1])
        sample(x,a,y,b)
        sample(x,a,x,a)
        sample(x,a,x,-a)
    for X in highs:
        x=X*u
        for d in range(7):
            sample(x,-u+d*g,x,-u+d*g)
print("adversarial normalized evaluations:", count)
