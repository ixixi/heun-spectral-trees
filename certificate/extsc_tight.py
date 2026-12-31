"""Kernel with a positive multiple of G in the denominator.

Run with Python 3.10 or newer in the same directory as extsc_kernel.py.
The output and proof are described in the verification appendix.
"""
from fractions import Fraction as Q
from math import lcm
from extsc_kernel import J, S, angular_check, ceil, err, pi, upper

def kernel(k,B=Q("2.3"),D=Q(".52"),e=Q(".825"),M=2048,L=32):
    """Return an upper rational bound on the integral of W^2/Y.

    Use exact integers or fractions for B,D,e. Call angular_check once.
    """
    assert all(isinstance(x,(int,Q)) for x in (B,D,e))
    assert k>=5 and M>0 and L>0 and M%L==0
    N=k+1
    assert B>0 and D>=0 and 0<=e<=B and (e*k)**2<=4*B*D*N*N
    T=M*N
    U=10**13
    V=10**9
    A=ceil((J(1,N)+err)*V,S)
    maxang=2325*V//1000
    assert 0<A<maxang
    # Tilde Q(j/M)=den/scale. All three coefficients below are integral.
    scale=2*k*M*M*lcm(B.denominator,D.denominator,e.denominator)
    c0=int(scale*B)
    c1=int(scale*D/(Q(2)*k*M*M))
    c2=int(scale*e/Q(M))
    assert (c0,2*k*M*M*c1,M*c2)==(scale*B,scale*D,scale*e)
    cells=[]
    y=block=0
    for j in range(T-1,-1,-1):
        den=c0+c1*j*(2*k*j-min(k*j,T-j))+c2*min(j,M)
        # The tent is affine on each cell. Integrate it exactly.
        num=min(k*j,T-j)+min(k*(j+1),T-j-1)
        y+=ceil(U*scale*num,2*k*M*M*den)
        h=ceil(U*N*N*scale,2*k*den)
        if T-j>1:
            h=min(h,ceil(y*T*T,(T-j-1)**2))
        block=max(block,h)
        if j%L==0:
            cells.append(block)
            block=0
    cells.reverse()
    if maxang>=2*A:
        peak=maxang*max(cells)
    else:
        peak=0
        for i,a in enumerate(cells):
            di=T-i*L
            best=0
            for j in range(i,len(cells)):
                c=A+ceil((maxang-2*A)*(T-(j+1)*L),di)
                best=max(best,c*cells[j])
            peak=max(peak,A*a+best)
    # The endpoint-shift factor improves to 2*pi^2/(3k).
    shift=4*pi*pi*(pi*pi/6-1)/(3*B*k**3)
    return upper(Q(peak,U*V)+shift)

if __name__=="__main__":
    angular_check()
    print(" k        e           J          J/4")
    for k in range(5,9):
        for e in map(Q,[".825",".85",".875","1","1.32"]):
            x=kernel(k,e=e)
            print(f"{k:2d} {float(e):8.3f} {float(x):11.7f} {float(x/4):11.7f}")
