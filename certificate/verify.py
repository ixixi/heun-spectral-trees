"""Full scalar certificate. Run with Python 3.10+ and GCC or Clang with __int128.
The proof and the analytic parts of the reduction are separate.
"""
from fractions import Fraction as Q
from pathlib import Path
from math import factorial, isqrt
from tempfile import TemporaryDirectory
import os
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Please enable assertions.")
here = Path(__file__).resolve().parent
os.chdir(here)
import check_SCtable
import check_SCcaps
import extsc_kernel
import extsc_tight
import extsc_sinc

B, J, C = Q('2.3'), Q('.52'), Q('1.814')
pi, low = extsc_kernel.pi, extsc_kernel.lo
assert pi < Q('3.141593') and pi**2 < 3*C**2
assert Q('1.526')**2 > Q('2.325')
assert Q('.647')**2 * 2*B*J > 1
assert Q('.785')**2 > Q(8,13)
assert Q('.785')*25/18 < Q('1.092')
def exp_partial(n):
    return sum((-Q('.76'))**i/factorial(i) for i in range(n+1))
exp_lo, exp_hi = exp_partial(15), exp_partial(16)
assert exp_lo > Q('.46766')
def sinc_low(x):
    return 1-x*x/6+x**4/120-x**6/5040
def goal(k):
    x=pi/(k+1)
    return 2*low*sinc_low(x)*sinc_low(2*x)
def uniform_tail():
    # Section on N >= 33 in the paper. All elementary constants are outward.
    L=B+Q('.875')-J/16
    root=Q(isqrt(int(J*L*10**20)),10**10)
    assert 0<root and root**2<=J*L
    y=1/(6*B)+1/(3*(B+Q('.875')))+pi/(2*root)-Q('.75')/(L+9*J/16)
    assert y < Q('1.1885') and y*Q(33,32)**2 < Q('1.265')
    shift=4*pi*pi*(pi*pi/6-1)/(3*B*32**3)
    assert shift<Q('.00012')
    m=Q('1.265')
    assert 2+(Q('2.325')-4)*Q(2,3)<Q('.884')
    assert ((2+Q('.884'))*m+shift)/4 < Q('.92')
    assert (2*m+9/(32*Q('.468'))+shift)/4 < Q('.92')
    return Q('.92')
def poly_max(c,l,h):
    a,b,g=(c[i]+c[i+3] for i in range(3))
    pts=[l,h]
    if g<0 and l < -b/(2*g) < h:
        pts.append(-b/(2*g))
    return max(a+b*p+g*p*p for p in pts)
def totals():
    rows=[list(map(int,line.split())) for line in Path('coefficients.txt').read_text().splitlines()]
    assert [(r[0],r[1]) for r in rows]==[(5,5),(6,7),(8,10),(11,15),(16,31),(32,0)]
    caps={k:v for k,h,r,v in check_SCcaps.rows if not r and h==k+1}
    assert (5,Q(21,4),False,823) in check_SCcaps.rows
    assert (0,1050,1004) in check_SCtable.table
    print('first  last    J/4 upper    error upper    target lower   margin lower')
    for start,end,dd,uu,*raw in rows:
        assert len(raw)==8 and min(raw[6:])>=0
        assert start==5 or (uu!=837 and raw[6:]==[0,0])
        assert uu>=max([caps.get(k,1050) for k in range(start,(end or 33)+1)])
        if start==5:
            assert uu==837
        d=Q(dd,1000)
        assert 0<d<=Q('1.75')
        c=[Q(x,1000) for x in raw]
        if end:
            j=max(extsc_tight.kernel(k,B,J,d/2,M=1024,L=32)/4 for k in range(start,end+1))
        else:
            assert d==Q('1.75')
            j=uniform_tail()
        P=Q(start+1,start)
        pmin=Q(end+1,end) if end else Q(1)
        base=poly_max(c,pmin,P) + d+B*(Q(1,2)-Q('.88')*exp_lo)+B*C**2*exp_hi*4*P/27
        ub=base+j
        lb=goal(start)
        assert lb-ub>Q('.02')
        def up(x):
            return float(Q(-(-x*10**6//1),10**6))
        def down(x):
            return -up(-x)
        print(f'{start:5d} {str(end or "inf"):>5} {up(j):12.6f} {up(ub):14.6f} {down(lb):15.6f} {down(lb-ub):14.6f}')
def main():
    subprocess.run([sys.executable,'check_SCphase.py'],check=True)
    check_SCtable.audit()
    check_SCcaps.audit()
    extsc_sinc.certify()
    extsc_kernel.angular_check()
    totals()
    sys.stdout.flush()
    with TemporaryDirectory() as temp:
        binary=str(Path(temp)/'verify_boxes')
        subprocess.run([os.environ.get('CXX','g++'),'-std=c++17','-O3','verify_boxes.cpp','-o',binary],check=True)
        with open('coefficients.txt','r') as f:
            subprocess.run([binary],stdin=f,check=True)
    print('All scalar checks passed.')
if __name__=='__main__':
    main()
