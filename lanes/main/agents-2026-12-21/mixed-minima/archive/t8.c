#include "laver.h"
// Test (G): crit k = n, crit x < n  =>  act(k*x, n) >= act(x, n) ?  count violations for n = 4 (and others)
int main(int argc,char**argv){
  int n=atoi(argv[1]); build(n);
  for(int lev=1; lev<=6; lev++){
    unsigned long long viol=0, tot=0, viol2=0; u32 exk=0, exx=0;
    for(u32 k=1u<<lev; k<M; k+=1u<<(lev+1)){ // v2(k)=lev
      if(k > (1u<<12)) break;
      for(u32 x=1; x< (1u<<10); x++){ if(v2(x)>=lev) continue; tot++;
        int ax=act(x,lev), ak=act(mul(k,x),lev);
        if(ak<ax){ viol++; if(!exk){exk=k;exx=x;} }
        if(ax>=N && ak<N) viol2++;
      }
    }
    printf("lev=%d: pairs=%llu viol(act(k*x)<act(x))=%llu viol2(sat lost)=%llu ex k=%u x=%u\n",lev,tot,viol,viol2,exk,exx);
  }
  return 0;
}
