"""Rational bounds on the mass-capped phase. Uses check_SCtable.py."""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt
from check_SCtable import table

if not __debug__:
    raise RuntimeError("Please keep assertions enabled.")

scale=10**9
grid=2000
assert grid%100==0
def ceil(x):
    return -((-x.numerator)//x.denominator)


def log_two(x):
    assert 1<=x<=2
    t=(x-1)/(x+1)
    return 2*sum(t**(2*j+1)/(2*j+1) for j in range(12))+2*t**25/(25*(1-t*t))


log2=log_two(Q(2))
def log_up(x):
    assert x>=1
    n=0
    while x>2:
        x/=2
        n+=1
    return log_two(x)+n*log2


@lru_cache(None)
def cap(k,u,large):
    if u>=1:
        return scale
    t=k*(1/u-1)
    s=Q(1)
    for j in range(16,0,-1):
        s=1+t*s/j
    v=Q(ceil(scale/s),scale)
    if v>=1:
        return scale
    ell=log_up(1/(1-v))/k
    ans=v/u+ell/(k+1)
    if large:
        ans=min(ans,ell)
    return min(ceil(scale*ans),scale)


def bound(k,kp,half=True,large=False):
    # Each bound reported in units of .001.
    assert kp>=4
    if not half:
        assert kp==4
    peak=0
    cut=19*grid//100
    arr=[]
    for i in range(cut+1):
        q=Q(i,grid)
        upper=Q(i+1,grid)
        x=Q("3.1415")*q
        y=Q("3.1416")*upper
        sq=(1-q)**2*(1-x*x/6+x**4/120)**2+(upper*y/3)**2
        S=grid-i if i==cut else max(grid//2,1+isqrt((grid**2*sq.numerator)//sq.denominator))
        D=min((v if half else w)*grid//1000 for m,w,v in table if m*grid<=100*i)
        T=scale if i==cut else cap(k,Q(i+1,grid)*kp,large)
        arr.append((T,D))
        for t,d in arr:
            peak=max(peak,T*S+t*max(0,d-S))
    return ceil(Q(1000*peak,grid*scale))


rows=(
    (5,6,False,837),
    (5,Q(21,4),False,823),
    (5,6,True,818),
    (5,Q(21,4),True,818),
    (6,7,False,866),
    (7,8,False,896),
    (8,9,False,922),
    (9,10,False,938),
    (10,11,False,949),
    (11,12,False,972),
)


def audit():
    for k,kp,large,limit in rows:
        a=bound(k,4,False,large)
        b=bound(k,kp,True,large)
        print(k,kp,large,a,b,limit)
        assert a<=818 and b<=limit

if __name__=="__main__":
    audit()
