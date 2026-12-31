// From the project root, run a C++17 build of this file with
// certificate/coefficients.txt on stdin. The output proposes new trees inside
// the original 400-leaf blocks of rows 0 and 1. Use --extra N for row 3 and
// row 4 from batch N. The original boundaries and
// every accepted leaf are checked independently by the Lean proofs.
#define main certificate_main
#include "verify_boxes.cpp"
#undef main
#include <fstream>
#include <string>
#include <vector>

namespace {
I score_box(const Parameters&K,Box X){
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
 // G(1-p(1-iN)) = (D-G)pz. The first factor is nonnegative for p <= P.
 T a=1-p*(1-iN),b1=p*z;
 a.l=max(I(0),a.l);
 b1.l=max(I(0),b1.l);
 if(a.h+b1.l>0) G.l=max(G.l,lo(Z(D.l)*b1.l,a.h+b1.l));
 if(a.l+b1.h>0) G.h=min(G.h,hi(Z(D.h)*b1.h,a.l+b1.h));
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
 // Factor out 1-u and collect the linear terms in p.
 T f=1-iN-z,A=pi*U,k=Q(785)*C,h=Q(1092)*C;
 T alt=(1-u)*top(k+p*(A-k*f),h+p*(Q(2,3)*A-h*f));
 MC=T(max(MC.l,alt.l),min(MC.h,alt.h));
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

struct Suggestion {
 std::string nodes;
 int depth=0;

 void visit_box(const Parameters &K,Box X,int n=0){
  depth=max(n,depth);
  if(score_box(K,X)>=0){
   nodes.push_back('x');
   return;
  }
  assert(n<101);
  int direction=-1;
  Z best=0;
  for(int i=0;i<4;++i){
   if(X[i].width()<2) continue;
   Box upper=X,lower=X;
   upper[i].l=lower[i].h=(X[i].l+X[i].h)/2;
   const Z score=Z(min(I(0),score_box(K,upper)))+min(I(0),score_box(K,lower));
   if(direction<0 || score>best){direction=i;best=score;}
  }
  assert(direction>=0);
  nodes.push_back(char('0'+direction));
  Box upper=X;
  upper[direction].l=X[direction].h=(X[direction].l+X[direction].h)/2;
  visit_box(K,upper,n+1);
  visit_box(K,X,n+1);
 }
};

// The preorder traversal lists the upper child first. The input plans also
// determine the module boundaries used by pack_plan.py and pack_tight.py.
size_t index_tree(const string &tree, vector<size_t> &ends, size_t i){
 assert(i<tree.size());
 if(tree[i]=='x') return ends[i]=i+1;
 assert('0'<=tree[i] && tree[i]<='3');
 return ends[i]=index_tree(tree,ends,index_tree(tree,ends,i+1));
}

struct Cursor {
 int start;
 int batch=0;
 size_t size=0;
 bool include(size_t leaves){
  if(size+leaves>400){
   size=0;
   ++batch;
  }
  size+=leaves;
  return batch>=start;
 }
};

void propose(Cursor &cursor,int row,const Parameters &K,const string &tree,const vector<size_t> &ends,
             size_t i,Box X,const string &path){
 const size_t leaves=(ends[i]-i+1)/2;
 if(leaves<=400){
  if(!cursor.include(leaves)) return;
  Suggestion t;
  t.visit_box(K,X);
  assert(!path.empty() && t.nodes.size()<=2*leaves-1);
  printf("%d %s %s\n",row,path.c_str(),t.nodes.c_str());
  return;
 }
 int axis=tree[i]-'0';
 Box upper=X;
 upper[axis].l=X[axis].h=(X[axis].l+X[axis].h)/2;
 propose(cursor,row,K,tree,ends,i+1,upper,path+"U");
 propose(cursor,row,K,tree,ends,ends[i+1],X,path+"L");
}
}

int main(int argc,char **argv){
 bool extra=argc==3 && string(argv[1])=="--extra";
 if(!extra && argc!=1) return 2;
 int start=0;
 if(extra){
  char *end;
  const long n=strtol(argv[2],&end,10);
  if(*end || end==argv[2] || n<0 || n>78) return 2;
  start=int(n);
 }
 for(int row=0;row<(extra?5:2);++row){
  int a,b,d,u;
  if(scanf("%d%d%d%d",&a,&b,&d,&u)!=4) return 1;
  assert(5<=a && a<=b && b<=31);
  Parameters K={T(Q(b+1,b).l,Q(a+1,a).h), T(Q(1,b+1).l,Q(1,a+1).h),
                Q(2300),Q(520),Q(d),Q(u),Q(1450),{}};
  for(auto &entry:K.c){
   int v;
   if(scanf("%d",&v)!=1) return 1;
   assert(-10000<=v && v<=10000);
   entry=Q(v);
  }
  if(extra && row<3) continue;
  Cursor cursor{row==4 ? start : 0};
  ifstream plan("certificate/row"+to_string(row)+".plan");
  int r,h;
  string tree;
  if(!(plan>>r>>h>>tree) || r!=row) return 1;
  vector<size_t> ends(tree.size());
  if(index_tree(tree,ends,0)!=tree.size()) return 1;
  propose(cursor,row,K,tree,ends,0,{T(0,K.P.h),T(0,S),T(0,S),T(0,S)},"");
 }
 return 0;
}
