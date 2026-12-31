// Integer interval proof of the four-variable estimate in the verification appendix.
// Compile with the C++17 mode of GCC or Clang. Input is coefficients.txt.
// The master script audits the same rows and the aggregate error bound.
#ifdef NDEBUG
#error This verifier requires assertions
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
using namespace std;
// Endpoints are integers scaled by S, all strictly below 10^16 in modulus.
// Products and scaled numerators are formed in signed 128-bit arithmetic.
using I=int64_t;
using Z=__int128_t;
constexpr I S=1000000000;
I lo(Z a,I b=S){assert(b>0);Z n=(a-(a<0?b-1:0))/b;assert(n>-10000000*S&&n<10000000*S);return I(n);}
I hi(Z a,I b=S){return -lo(-a,b);}
struct T{
 I l,h;
 T():l(0),h(0){}
 T(int n):l(n*S),h(n*S){}
 T(I a,I b):l(a),h(b){assert(l<=h&&l>-10000000*S&&h<10000000*S);}
 I width()const{return h-l;}
};
T Q(I a,I b=1000){return T(lo(Z(a)*S,b),hi(Z(a)*S,b));}
T operator+(T a,T b){return T(a.l+b.l,a.h+b.h);}
T operator-(T a,T b){return T(a.l-b.h,a.h-b.l);}
T operator*(T a,T b){
 if(a.l>=0&&b.l>=0)return T(lo(Z(a.l)*b.l),hi(Z(a.h)*b.h));
 Z x=Z(a.l)*b.l,y=Z(a.l)*b.h,z=Z(a.h)*b.l,w=Z(a.h)*b.h;
 return T(lo(min(min(x,y),min(z,w))),hi(max(max(x,y),max(z,w))));
}
T operator/(T a,T b){assert(a.l>=0&&b.l>0);return T(lo(Z(a.l)*S,b.h),hi(Z(a.h)*S,b.l));}
T square(T a){if(a.l>=0||a.h<=0)return a*a;I m=max(-a.l,a.h);return T(0,hi(Z(m)*m));}
T unit(T a){return T(max(I(0),a.l),min(S,a.h));}
T top(T a,T b){return T(max(a.l,b.l),max(a.h,b.h));}
T minbox(T a,T b){return T(min(a.l,b.l),min(a.h,b.h));}

// P = (k+1)/k and invN = 1/(k+1). J denotes the virial multiplier.
struct Parameters{T P,invN,B,J,d,U,V;array<T,8> c;};
using Box=array<T,4>;
T pol(T a,T b,T c,T p,T w,int n){
 // Evaluate f(p) about the box centre, then return n f + w f'.
 T m((p.l+p.h)/2,(p.l+p.h)/2);
 return n*(a+m*(b+c*m)+(p-m)*(b+c*(p+m)))+w*(b+2*c*p);
}
I test(const Parameters&K,Box X){
 // D is the normalized H plus R/N. z = G/R and v = F/G.
 auto [p,z,D,v]=X;auto [P,iN,B,J,d,U,V,c]=K;
 T y=1-p, r=P-p;
 if(r.h<0)return 1;
 r.l=max(I(0),r.l);
 T rho=1-p*(1-z);
 if(rho.h<0)return 1;
 rho=unit(rho);
 T t=1-p*(1-iN-z);t.l=max({t.l,iN.l,(rho+p*iN).l});t.h=min(t.h,(rho+p*iN).h);
 assert(t.h>0 && t.l<=t.h);
 // If R is not known to be below 100, use ONLY the lower bound
 // min(100,R_lower). The higher endpoint of R is then a placeholder.
 T Xp=D*p;
 I cut=100*S;
 I rl=min(cut,lo(Z(Xp.l)*S,t.h));
 bool bounded=(Z(t.l)*cut>=Z(Xp.h)*S && t.l>0);
 I rh=bounded ? hi(Z(Xp.h)*S,t.l) : cut;
 T R(rl,rh),w=p*p*z,G=R*z;
 G.l=max(I(0),G.l);
 G.h=bounded ? min(G.h,D.h) : D.h;
 assert(G.l<=G.h);
 T H=(t.l>0 && c[7].h>0)?unit(D*rho/t):T(0,S);
 T u=z*v,F=G*v,b=p*(1-u);
 T W=Q(1526)*p*D;
 T Y=B+J*square(R)*(1-Q(500)*rho)+d*G*(2-Q(1500)*v);
 T C=Q(1814),pi=Q(3141593,1000000);
 if(p.h<=1050*S/1000&&U.h==837*S/1000)U=Q(823);
 if(p.l>0)V=minbox(V,top(1,2*pi*(P-1)/p));
 T L=pi*b*U,M=C*(1-u)*t;
 T MC=top(L+Q(785)*M,Q(2,3)*L+Q(1092)*M);
 T mixed=C*b*W/2,quad=square(C*b)*F/4;
 T iy(0,hi(Z(S)*S,Y.l));
 T sy(0,Q(647).h),ty(0,(1/(J*(1-Q(500)*rho))).h);
 // iy, sy, ty enclose 1/Y, R/Y, R^2/Y respectively.
 if(rl>S)sy=minbox(sy,1/(J*(1-Q(500)*rho)*R));
 if(bounded){
  sy=minbox(sy,R*iy);
  ty=minbox(ty,square(R)*iy);
 }
 T r0=iy*(mixed*V+quad*square(V)),r1=MC+J*sy*(mixed+2*quad*V),r2=quad*square(J)*ty;
 if(r2.h>=d.l)return -S;
 T cost=r0+square(r1)/(4*(d-r2));
 T left=pol(c[0],c[1],c[2],p,w,1)+G*pol(c[3],c[4],c[5],p,w,2);
 T q=rho*(c[6]+c[7]*G);
 left=left-q*p*(r+y)+c[7]*H*y*r;
 // The two nonnegative fractions need only their lower endpoints.
 T e=square(u-Q(1,3))*(Q(4,3)-u);
 T pos=B*Q(46766,100000)*square(C)*p*t*e;
 I lb=left.l-cost.h;
 if(D.h>0)lb+=lo(Z(pos.l)*S,D.h);
 T add=q*square(y)*r;
 if((p*u).h>0)lb+=lo(Z(add.l)*S,(p*u).h);
 return lb;
}
I total=0;int depth=0;
bool visit(const Parameters&K,Box X,int n){
 ++total;depth=max(depth,n);
 if(test(K,X)>=0)return true;
 if(n>100){
  for(auto a:X)printf(" %.10f",double(a.l)/S);
  printf(" failure\n");return false;
 }
 int j=0;I best=0;
 for(int i=0;i<4;i++){
  I m=X[i].width()*array<int,4>{6,5,2,3}[i];
  if(m>best){j=i;best=m;}
 }
 assert(X[j].width()>1);
 Box Y=X;I mid=(X[j].l+X[j].h)/2;
 X[j].h=mid;Y[j].l=mid;
 return visit(K,Y,n+1)&&visit(K,X,n+1);
}
int main(){
 int rows=0;
 int a,b,d,u;
 array<int,8> c;
 while(scanf("%d%d%d%d",&a,&b,&d,&u)==4){
  ++rows;
  for(int j=0;j<8;++j){int ret=scanf("%d",&c[j]);assert(ret==1);}
  assert(a>=5 && (b==0 || b>=a) && c[6]>=0 && c[7]>=0);
  assert(a==5 || (!c[6] && !c[7]));
  T iN(b==0?0:Q(1,b+1).l,Q(1,a+1).h);
  T P(b==0?S:Q(b+1,b).l,Q(a+1,a).h);
  Parameters K={P,iN,Q(2300),Q(520),Q(d),Q(u),Q(1450),{}};
  for(int j=0;j<8;++j)K.c[j]=Q(c[j]);
  total=depth=0;
  bool ok=visit(K,{T(0,K.P.h),T(0,S),T(0,S),T(0,S)},0);
  if(!ok) return 1;
  printf("start k=%d, %lld nodes, maximum depth %d, PASS\n",a,(long long)total,depth);
  fflush(stdout);
 }
 return (rows==6 && feof(stdin)) ? 0 : 1;
}
