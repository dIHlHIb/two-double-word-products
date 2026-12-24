"""All-p certificate for the last reductions of Theorem 1.
Polynomials list coefficients in increasing degree. The analytical
reductions to bounded indices and signs in Sections 1-3 are hypotheses.
This file does not import the rounding simulator.
"""
from itertools import zip_longest


def add(a,b):
    return [x+y for x,y in zip_longest(a,b,fillvalue=0)]


def times(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return c


def diff(a,b):
    return add(a,[-x for x in b])


def positive(a):
    """Strip a positive power of u. Drop positive higher terms.
    Bound every negative term below by its value at 1/256."""
    t = a[:]
    while t and not t[0]:
        t.pop(0)
    assert t
    lower = t[0]
    for c in t[1:]:
        lower = 256*lower+min(0,c)
    assert lower>0, a


def product(h,k,a,b):
    return times([1,h+1,-a],[1,k+1,-b])


def nearest_four(x):
    q,r=divmod(x,4)
    return 4*(q+int(r>2 or (r==2 and q%2)))


def cross_offsets(h,k,a,b):
    # First order. Both cross products are >= u after rounding.
    # Both unrounded arguments have the form N+odd-epsilon,
    # 0<epsilon<=64/256. Then j rounds to the 4g grid.
    assert 0<h*b<=64 and 0<k*a<=64
    return h*k+nearest_four(h+k-a-b-2)


def possible(d, twice_bound):
    # Exact argument minus proposed output equals d-epsilon,
    # 0 < epsilon <= twice_bound*u/2. A competitive rounding
    # has magnitude in [1-40/256,1]. All endpoints scaled by 512.
    lo,hi = d*512-twice_bound,d*512
    return (lo<=512 and hi>432) or (lo<=-432 and hi>-512)


def cells(i):
    for h in range(2,11,2):
        for k in range(2,11,2):
            if i==1 and h+k<=10:
                for a in range(1,k+1,2):
                    for b in range(1,h+1,2):
                        yield (h,k,a,b),cross_offsets(h,k,a,b)
            if i==3 and h+k<=8:
                # q/g=N+Q, j/g=2N-D. The second cross term
                # must be < u, so A>0. B=0 needs even y.
                for a in range(1,28):
                    for b in range(h+2):
                        if b==0 and k%4:
                            continue
                        # Epsilon for q is 1-R+HBu.
                        assert 2*256*(a+b+h*b)-2*a*b-256>0
                        bound=2*(a+b+h*b)+1
                        for Q in range(0,h+3,2):
                            if not possible(h-b+1-Q,bound):
                                continue
                            for D in range(2,h*k,4):
                                if possible(Q+k-a+D,2*k*a):
                                    yield (h,k,a,b),nearest_four(h*k-D)


def certify(i):
    if i==1:
        top,den=[5,-8,1],product(2,4,1,1)
        line,cap,limit=[5,-48],[10],10
        exterior,edge=[9],[8]
        goal=[(2,4,1,1),(4,2,1,1)]
    else:
        top,den=[4,-15,6],product(2,2,3,2)
        line,cap,limit=[4,-39],[8,1],11
        exterior,edge=[14,1],[6,1]
        goal=[(2,2,3,2)]
    # Lower comparison line, two exterior cases and P cutoff.
    positive(diff(top,times(den,line)))
    pos2=times([2,-4,2],line)
    positive(diff(times(pos2,[1 if i==1 else 2]),exterior))
    positive(diff(pos2,edge))
    positive(diff(times(times([2],[1,limit]),line),cap))
    if i==3:
        positive(diff([1,12,-62],[1,11]))
    # The high product is 1+(H+K)u+HKg, with e=HKg.
    # The output is exactly 1+(H+K+2)u+Wg.
    hits=[]
    n=0
    for key,W in cells(i):
        h,k,a,b=key
        P=product(*key)
        Z=[1,h+k+2,W]
        delta=diff(Z,P)
        assert delta[:2]==[0,0]
        # Cross multiply both signed errors. Strict for all u>0
        # through 1/256, or identically equal as a polynomial.
        for sign in [-1,1]:
            gap=diff(times(top,P),times(times(den,delta[2:]),[sign]))
            if any(gap):
                positive(gap)
            else:
                hits.append(key)
        n+=1
    assert hits==goal
    print("DWTimesDW%d: %d cells, equality (H,K,A,B)"%(i,n),hits)


assert __debug__
for algorithm in [1,3]:
    certify(algorithm)
