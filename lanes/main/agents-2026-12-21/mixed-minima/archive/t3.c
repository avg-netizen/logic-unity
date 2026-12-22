#include "laver.h"
// orbits: c -> x -> y -> z (-> t) all <N. print distinct minimal data
static unsigned char seen4[26][26][26][26];
int main(int argc,char**argv){
  int n=atoi(argv[1]); build(n);
  for(u32 a=1;a<M;a++){ int c=v2(a); int x=act(a,c); if(x>=N) continue; int y=act(a,x); if(y>=N) continue; int z=act(a,y); if(z>=N) continue; 
    if(!seen4[c][x][y][z]){seen4[c][x][y][z]=1;}
    int t=act(a,z); if(t<N) printf("5-orbit a=%u: %d %d %d %d %d\n",a,c,x,y,z,t);
  }
  for(int c=0;c<N;c++) for(int x=0;x<N;x++) for(int y=0;y<N;y++){ int any=0; for(int z=0;z<N;z++) if(seen4[c][x][y][z]){ if(!any){printf("(%d,%d,%d):",c,x,y);any=1;} printf(" %d",z);} if(any)printf("\n"); }
  return 0;
}
