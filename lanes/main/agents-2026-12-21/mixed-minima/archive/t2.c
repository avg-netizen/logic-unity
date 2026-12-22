#include "laver.h"
// print triples (c,x,y): exists a, v2(a)=c, a(c)=x, a(x)=y, y<N
static unsigned char seen[32][32][32];
int main(int argc,char**argv){
  int n=atoi(argv[1]); build(n);
  for(u32 a=1;a<M;a++){ int c=v2(a); int x=act(a,c); if(x>=N) continue; int y=act(a,x); if(y>=N) continue; seen[c][x][y]=1; }
  for(int c=0;c<N;c++) for(int x=0;x<N;x++){ int any=0; for(int y=0;y<N;y++) if(seen[c][x][y]){ if(!any){printf("(%d,%d):",c,x);any=1;} printf(" %d",y);} if(any)printf("\n"); }
  return 0;
}
