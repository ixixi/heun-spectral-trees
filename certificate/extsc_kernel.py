"""Rational sector and spatial kernel bounds. See the verification appendix."""
from fractions import Fraction as Q
from math import factorial, isqrt

if not __debug__:
    raise RuntimeError("Please enable assertions.")

def ceil(a,b):
    return -((-a)//b)

def upper(x,scale=10**10):
    return Q(ceil(x.numerator*scale,x.denominator),scale)

def sqrtup(x,scale=10**10):
    return Q(isqrt(x.numerator*scale**2//x.denominator)+1,scale)

def logup(x):
    assert x >= 1
    if x>2:
        return logup(x/2)+logup(Q(2))
    t=(x-1)/(x+1)
    return 2*sum(t**(2*j+1)/(2*j+1) for j in range(16))+2*t**33/(33*(1-t*t))

def atan(x):
    return sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(20))

lo,pi=Q("3.1415926535"),Q("3.1415926536")
a5,a239=atan(Q(1,5)),atan(Q(1,239))
assert lo<16*a5-4*(a239+Q(1,41*239**41))
assert 16*(a5+Q(1,41*5**41))-4*a239<pi
C=Q("1.8138")
assert 3*C*C>pi**2
assert sum(Q(1,j**3) for j in range(2,31))+Q(1,1800)<Q(".203")
# Evaluate J(2 pi t), 0<=t<=1.  Replace pi by its upper endpoint in
# both slots.  The total error in J is below 1e-8.  See the proof.
S=10**18
poly=[0]*43
poly[0]=2*S
for j in range(21):
    m=2*j
    for h,w in [(1,pi),(2,-1)]:
        coeff=-2*(-1)**j*w*(2*pi)**(m+h)/(factorial(m)*(m+h)*(m+h+1)*(m+h+2))
        poly[m+h]=int(S*coeff)
assert 2*pi*(2*pi)**43/factorial(42)<Q("1e-10")
err=10**10
def J(n,d):
    v=0
    for c in reversed(poly):
        v=c+v*n//d
    return v

def angular_check():
    # Error audit for J(2 pi t) and derivatives in t.
    r=2*pi
    tail_cos=r**42/factorial(42)
    tail_sin=r**41/factorial(41)
    tail=(r*pi*tail_cos,r*pi*tail_cos,r*r*(tail_cos+pi*tail_sin))
    for i in range(3):
        shift=(pi-lo)*r**i*(2*i+1+2*(pi+2))
        rounding=Q(43*(42**i+1),S)
        assert tail[i]+shift+rounding < Q(1,10**(8 if i==0 else 6))
    assert (2+pi)*r**3/10<132
    assert Q(4,3)*(1+pi)<6
    assert Q(3,2)*r*r<60
    # Derivatives in t of J(2 pi t). Total error < 1e-6.
    def derivative(t,M,n):
        v=0
        for j in range(42,n-1,-1):
            v=poly[j]*factorial(j)//factorial(j-n)+v*t//M
        return v
    M=8192
    for i in range(M+1):
        assert derivative(i,M,2)>S//10**6+ceil(132*S,M)
    # The Hessian norm of D on the closed triangle is <6.
    M=128
    vals=[J(i,M) for i in range(M+1)]
    limit=2325*S//1000-ceil(60*S,M*M)
    for i in range(M+1):
        left=2*S-vals[i]+err-(derivative(i,M,1)-S//10**6)*i//M
        assert left<limit
        for j in range(1,min(i,M-i)+1):
            v=vals[i+j]-err
            assert (i+j)*(i*(vals[i]+err-v)+j*(vals[j]+err-v))<i*j*limit

def kernel(k,B=Q("2.2"),D=Q(".3"),M=512,L=32):
    """Upper bound including both variable-width errors, returned as a Fraction.

    B,D must be exact integers or fractions. L is the coarsening factor for
    the outer grid. Larger M gives tighter bounds. Call angular_check once.
    """
    assert isinstance(B,(int,Q)) and isinstance(D,(int,Q)) and B>0 and D>=0
    assert M%L==0
    N=k+1
    P=Q(N,k)
    T=M*N
    U=10**12
    V=10**7
    A=ceil((J(1,N)+err)*V,S)
    maxang=2325*V//1000
    eta=8*pi*pi/(3*N)
    ev=ceil(eta.numerator*V,eta.denominator)
    # B+D R(R-H0/2) at left endpoint j/M equals den[j]/scale.
    scale=2*k*M*M*B.denominator*D.denominator
    c0=int(scale*B)
    c1=int(scale*D/(Q(2)*k*M*M))
    den=[c0+c1*j*(2*k*j-min(k*j,T-j)) for j in range(T+1)]
    assert min(den)>0 and all(a<=b for a,b in zip(den,den[1:]))
    Y=Ylow=Z=0
    h=[]
    ratio=[]
    for j in range(T-1,-1,-1):
        fmin=min(k*j,T-j-1)
        fmax=min(k*(j+1),T-j)
        Y+=ceil(U*scale*fmax,k*M*M*den[j])
        Ylow+=U*scale*fmin//(k*M*M*den[j+1])
        Z+=ceil(U*scale*min(maxang*fmax,ev*(T-j)),V*k*M*M*den[j])
        r=min(ev,maxang) if j>=M else min(maxang,ceil(Z*V,Ylow))
        # Y(v)/(1-v/N)^2. The triangular tail estimate remains valid
        # on the last cell and removes the cancellation at N.
        z=ceil(U*N*N*scale,2*k*den[j])
        if T-j>1:
            z=min(z,ceil(Y*T*T,(T-j-1)**2))
        h.append(z)
        ratio.append(r)
    h.reverse()
    ratio.reverse()
    # Optimize over r<=v cell pairs. For each coarse block take the max
    # normalized area and max ratio separately. All data use integers.
    cells=[(max(h[j:j+L]),max(ratio[j:j+L])) for j in range(0,T,L)]
    peak=0
    for i,(a,_) in enumerate(cells):
        di=T-i*L
        candidate=A*a
        if candidate+maxang*max(h[i*L:])<peak:
            continue
        extra=0
        for j in range(i,len(cells)):
            b,r=cells[j]
            c=r-A if r>=2*A else A+ceil((r-2*A)*(T-(j+1)*L),di)
            extra=max(extra,b*c)
        peak=max(peak,candidate+extra)
    shift=4*P*(pi*pi/6-1)/(B*k*k)
    return upper(Q(peak,U*V)+shift)

if __name__=='__main__':
    angular_check()
    print(" k    bound J   bound J/4")
    for k in range(5,19):
        x=kernel(k)
        print(f"{k:2d} {float(x):10.6f} {float(x/4):10.6f}")
