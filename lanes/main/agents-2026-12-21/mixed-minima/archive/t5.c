#include "laver.h"
int main(int argc,char**argv){
  int n=atoi(argv[1]); int amax=atoi(argv[2]); build(n);
  printf("N=%d; rows a: crit | images of levels 0..%d (.. = >=N)\n",N,N-1);
  for(u32 a=1;a<=amax;a++){ printf("%3u: o=%2d |",a,v2(per[a])); for(int x=0;x<N && x<12;x++){int y=act(a,x); if(y>=N)printf("  .."); else printf(" %3d",y);} printf("\n"); }
  return 0;
}
