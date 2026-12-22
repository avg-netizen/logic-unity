#include "laver.h"
// check: for every a<2^N, act(a, v2(a)) == position of lowest zero bit of a at or above v2(a) (capped at N)
int main(int argc,char**argv){
  int n=atoi(argv[1]); build(n); unsigned long long bad=0;
  for(u32 a=1;a<M;a++){ int c=v2(a); int z=c; while(z<N && (a>>z&1)) z++; if(act(a,c)!=z) bad++; }
  printf("N=%d violations=%llu\n",N,bad); return 0; }
