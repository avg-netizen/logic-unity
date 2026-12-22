#include "laver.h"
// M(c,x) = min over a with v2(a)=c of act(a,x), x>=c
int main(int argc,char**argv){
  int n=atoi(argv[1]); build(n);
  static int Mx[32][32]; for(int c=0;c<32;c++)for(int x=0;x<32;x++)Mx[c][x]=99;
  for(u32 a=1;a<M;a++){ int c=v2(a); for(int x=c;x<N;x++){int y=act(a,x); if(y<Mx[c][x])Mx[c][x]=y;} }
  printf("M(c,x): rows c, cols x (.. = >=N)\n    ");
  for(int x=0;x<N;x++)printf("%3d",x); printf("\n");
  for(int c=0;c<N;c++){ printf("%3d:",c); for(int x=0;x<N;x++){ if(x<c)printf("   "); else if(Mx[c][x]>=N)printf(" .."); else printf("%3d",Mx[c][x]);} printf("\n"); }
  return 0;
}
