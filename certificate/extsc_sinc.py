"""Rational proof of a 1.45 bound for two oppositely oriented means."""
from fractions import Fraction as Q
from math import factorial

if not __debug__:
    raise RuntimeError("Please enable assertions.")

def atan20(x):
    return sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(20))

def certify():
    a,b=atan20(Q(1,5)),atan20(Q(1,239))
    pi=Q("3.1415926536")
    assert pi-Q("1e-10")<16*a-4*(b+Q(1,41*239**41))
    assert 16*(a+Q(1,41*5**41))-4*b<pi
    M=128
    S=10**12
    # Integrate the degree-40 Taylor polynomial of exp(2itx) on 0<=t<=1.
    # For each mesh value replace both components by integers divided by S.
    error=(2*pi)**41/factorial(42)+Q("1e-10")+Q(2,S)
    vals=[]
    for j in range(M+1):
        r=2*pi*j/M
        re=sum((-1)**m*r**(2*m)/factorial(2*m+1) for m in range(21))
        im=sum((-1)**m*r**(2*m+1)/factorial(2*m+2) for m in range(20))
        vals.append((int(S*re),int(S*im)))
    sq=max((a-c)**2+(b+d)**2 for a,b in vals for c,d in vals)
    margin=Q("1.45")-2*error-(pi/M)**2/3
    assert margin>0 and sq<margin**2*S*S
    print("Verified a strict upper bound of 1.45 on the entire square.")

if __name__=="__main__":
    certify()
