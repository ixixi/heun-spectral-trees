"""Additional rational certificate for the two-sector transport table."""
from check_SCphase import S, angular
from itertools import combinations

# Each row is (minimum width fraction in hundredths, general bound in
# thousandths, bound for total width <= 1/2 in thousandths).
table = (
    (0,1050,1004), (8,970,952), (9,958,938), (10,945,923),
    (11,932,905), (12,919,886), (13,905,866), (14,890,844),
    (15,876,821), (16,861,818), (17,846,818), (18,830,818),
    (19,818,818),
)


def cross(x,y):
    a,b,c=x
    d,e,f=y
    return b*f-c*e,c*d-a*f,a*e-b*d


def dot(x,y):
    return x[0]*y[0]+x[1]*y[1]+x[2]*y[2]


triples=tuple(combinations(range(6),3))


def cell(i,j,n,limit):
    r=i+j
    z=min(max(n//2,r),r+2)
    normal=((1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(r,i,j))
    # Each right side is multiplied by n relative to the normals.
    h=(n,n,n,2*(n-i),2*(n-j),2*z*(n-z)+4*n)
    c,d,e,f=angular(i,n)
    g,l,m,o=angular(j,n)
    re=(c-g,e,-m)
    im=(d+l,f,o)
    num=limit*(S//1000)*n-62832*(S//10000)-8*(S//10**11)*n
    if num<=0:
        return False
    for x,y,z in triples:
        a,b,c=normal[x],normal[y],normal[z]
        u=cross(b,c)
        det=dot(a,u)
        if not det:
            continue
        v,w=cross(c,a),cross(a,b)
        a0,a1,a2=(h[x]*t for t in u)
        b0,b1,b2=(h[y]*t for t in v)
        c0,c1,c2=(h[z]*t for t in w)
        D=abs(det)
        H=D*n
        I=D*h[3]
        J=D*h[4]
        K=D*h[5]
        K2=(num*det)**2
        for sign in (1,-1):
            x0=a0+sign*b0
            x1=a1+sign*b1
            x2=a2+sign*b2
            for side in (1,-1):
                t0=x0+side*c0
                t1=x1+side*c1
                t2=x2+side*c2
                if abs(t0)>H or abs(t1)>H or abs(t2)>H:
                    continue
                if abs(t0+t1)>I or abs(t0+t2)>J:
                    continue
                if abs(r*t0+i*t1+j*t2)>K:
                    continue
                p=dot(re,(t0,t1,t2))
                q=dot(im,(t0,t1,t2))
                if p*p+q*q>K2:
                    return False
    return True


def audit(rows=table):
    todo=[(0,0,2),(1,0,2),(1,1,2)]
    cells=depth=0
    while todo:
        i,j,n=todo.pop()
        if j>i or i+j>n:
            continue
        limits=[min(a,b) if 2*(i+j)<=n else a for m,a,b in rows if m*n<=100*(j+1)]
        if not limits:
            continue
        cells+=1
        depth=max(n,depth)
        if not cell(i,j,n,min(limits)):
            assert n<65536,(i,j,n,min(limits))
            todo.extend((2*i+p,2*j+q,2*n) for p in range(2) for q in range(2))
    print("Cells",cells,"largest denominator",depth)
    for m,a,b in rows:
        print(f"{m/100:.2f}   {a/1000:.3f}   {b/1000:.3f}")


if __name__=="__main__":
    audit()
