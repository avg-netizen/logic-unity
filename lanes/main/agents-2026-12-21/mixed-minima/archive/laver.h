// Laver table A_N with period-compressed rows. Elements 1..2^N.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint32_t u32; typedef uint64_t u64;
static int N; static u32 M; // M = 2^N
static u32 *per;  // per[a] = period (power of two) of row a, for 1<=a<M
static u64 *off;  // offset into pool
static u32 *pool; static u64 poolsz, poolcap;
static inline u32 mul(u32 a, u32 b){ // a*b in A_N, a,b in 1..M
  if(a==M) return b;
  u32 r = (b-1) & (per[a]-1);
  return pool[off[a]+r];
}
static void build(int n){
  N=n; M=1u<<N; per=malloc(sizeof(u32)*(M+1)); off=malloc(sizeof(u64)*(M+1));
  poolcap = (u64)M*8; pool=malloc(sizeof(u32)*poolcap); poolsz=0;
  for(u32 a=M-1;a>=1;a--){
    off[a]=poolsz; u32 v=a+1; u32 cnt=0;
    for(;;){
      if(poolsz+1>poolcap){poolcap*=2; pool=realloc(pool,sizeof(u32)*poolcap); if(!pool){fprintf(stderr,"oom\n");exit(1);} }
      pool[poolsz++]=v; cnt++;
      if(v==M) break;
      v = mul(v,a+1);
    }
    per[a]=cnt;
  }
}
static inline int v2(u32 x){ return __builtin_ctz(x); }
// action of a on level x: v2(a*2^x), x<=N
static inline int act(u32 a,int x){ return v2(mul(a,1u<<x)); }
