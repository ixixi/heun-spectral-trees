// Search for a small subdivision for HeunSpectralTrees.Finite.BoxPlan.
// The arithmetic below is used only to guide the choice of a tree.
// Lean recomputes every accepted leaf, including every rounding operation.
#define main original_certificate_main
#include "verify_boxes.cpp"
#undef main
#include <string>

namespace {
struct Suggestion {
 std::string nodes;
 int depth=0;

 void visit_box(const Parameters &K,Box X,int n=0){
  depth=max(n,depth);
  if(test(K,X)>=0){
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
   const Z score=Z(min(I(0),test(K,upper)))+min(I(0),test(K,lower));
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
}

int main(int argc,char**argv){
 const bool sample=argc==2 && std::string(argv[1])=="--sample";
 if(argc!=1 && !sample) return 2;
 int a,b,d,u;
 for(int row=0;row<6;++row){
  if(scanf("%d%d%d%d",&a,&b,&d,&u)!=4) return 1;
  assert(5<=a && a<=32 && (b==0 || (a<=b && b<=31)));
  T iN(b==0 ? 0 : Q(1,b+1).l,Q(1,a+1).h);
  T P(b==0 ? S : Q(b+1,b).l,Q(a+1,a).h);
  Parameters K={P,iN,Q(2300),Q(520),Q(d),Q(u),Q(1450),{}};
  for(T &entry:K.c){
   int m;
   if(scanf("%d",&m)!=1) return 1;
   assert(-10000<=m && m<=10000);
   entry=Q(m);
  }
  if(sample && row!=5)continue;
  Suggestion tree;
  tree.visit_box(K,{T(0,sample ? 400000000 : K.P.h),T(0,S),T(0,S),T(0,S)});
  printf("%d %d %s\n",row,tree.depth,tree.nodes.c_str());
 }
 return 0;
}
