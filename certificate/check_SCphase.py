"""Rational certificate for the moving-sector derivative in the verification appendix."""
from functools import lru_cache
from fractions import Fraction as Q
from math import factorial

if not __debug__:
    raise RuntimeError("Please keep assertions enabled.")


def atan20(n):
    return sum(Q((-1)**i, (2*i+1)*n**(2*i+1)) for i in range(20))


P = Q("3.1415926535898")
a, b = atan20(5), atan20(239)
assert P-Q("1e-13") < 16*a-4*(b+Q(1, 41*239**41))
assert 16*(a+Q(1, 41*5**41))-4*b < P

S = 10**16
T = 42
assert (2*P)**T/factorial(T)+2*Q("1e-13")+Q(2*T,S) < Q("1e-11")
coeff = []
for m in range(T):
    q = S*(-1)**((m+1)//2)*(2*P)**m/(factorial(m)*(m+2))
    coeff.append((int(q/(m+1)),int(q)))


@lru_cache(None)
def angular(i,n):
    # Return 10^16 times the real and imaginary parts of the two
    # complex integrals, with per-component error below 10^{-11}.
    c,d,e,f = 0,0,0,0
    for m in range(T-1,-1,-1):
        x,y = coeff[m]
        c,d,e,f = c*i//n,d*i//n,e*i//n,f*i//n
        if m%2:
            d+=x
            f+=y
        else:
            c+=x
            e+=y
    return c,d,e,f


def cell(i,j,n,limit):
    # The triangular input is 0<=b<=a, a+b<=1. The corner is (i/n,j/n).
    r=i+j
    # The slab normal at the lower corner, in units 1/n^2.
    w=(r*n,i*n,j*n)
    # Exact slab height bound including change in the normal.
    z=min(max(n//2,r),r+2)
    h=2*z*(n-z)+4*n
    c,d,e,f=angular(i,n)
    g,l,m,o=angular(j,n)
    re=(c-g,e,-m)
    im=(d+l,f,o)
    num=limit*n-62832*(S//10000)-8*(S//10**11)*n
    if num<=0:
        return False
    def good(x,y,v):
        return (x*x+y*y)*n*n<=num*num*v*v
    # For an edge parallel to coordinate t, try both end vertices and
    # both intersections with the slab. Central symmetry fixes one sign.
    for t in range(3):
        p,q=(t+1)%3,(t+2)%3
        for sign in (-1,1):
            x=re[p]+sign*re[q]
            y=im[p]+sign*im[q]
            u=w[p]+sign*w[q]
            v=w[t]
            for side in (-1,1):
                if abs(u+side*v)<=h:
                    if not good(x+side*re[t],y+side*im[t],1):
                        return False
                z=side*h-u
                if v and abs(z)<=v:
                    if not good(x*v+z*re[t],y*v+z*im[t],v):
                        return False
    return True


def audit(limit=Q("1.05")):
    lim=limit*S
    assert lim.denominator==1
    # Scale is divisible by the denominator, so limb arithmetic below
    # uses only integers.
    lim=lim.numerator
    todo=[(0,0,2),(1,0,2),(1,1,2)]
    cells=depth=0
    while todo:
        i,j,n=todo.pop()
        if j>i or i+j>n:
            continue
        cells+=1
        depth=max(n,depth)
        if not cell(i,j,n,lim):
            assert n<65536,(i,j,n)
            todo.extend((2*i+p,2*j+q,2*n) for p in range(2) for q in range(2))
    print("Upper bound",limit,"cells",cells,"largest denominator",depth)


if __name__=="__main__":
    audit()
