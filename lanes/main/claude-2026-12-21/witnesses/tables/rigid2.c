// L1: do (k = crit level, m = a(k), n = a(m)), all visible below N, determine the action of a on the levels strictly between k and m?
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
int M; uint32_t S; uint32_t **row; uint8_t *lp;
static inline uint32_t mul(uint32_t a, uint32_t b){ if(a==S) return ((b-1)&(S-1))+1; return row[a][(b-1)&((1u<<lp[a])-1)]; }
static inline int v2(uint32_t x){ if(x==S) return M; return __builtin_ctz(x); }
int main(int argc,char**argv){ M=atoi(argv[1]); S=1u<<M; row=calloc(S+1,sizeof(uint32_t*)); lp=calloc(S+1,1);
  for(uint32_t a=S-1;a>=1;a--){ uint32_t c=4,len=0; uint32_t*r=malloc(c*4); uint32_t cur=a+1;
    for(;;){ if(len==c){c*=2;r=realloc(r,c*4);} r[len++]=cur; if(cur==S)break; cur=mul(cur,a+1);} row[a]=r; int l=0; while((1u<<l)<len)l++; lp[a]=l; }
  static uint32_t rep[32][32][32]; static long cnt[32][32][32]; long groups=0,multi=0,bad=0,badgroups=0; static char isbad[32][32][32];
  for(uint32_t v=1;v<S;v++){ int k=v2(v); int m=v2(mul(v,1u<<k)); if(m>=M) continue; int n=v2(mul(v,1u<<m)); if(n>=M) continue;
    if(cnt[k][m][n]==0){ rep[k][m][n]=v; groups++; } else { if(cnt[k][m][n]==1) multi++; uint32_t u=rep[k][m][n]; int diff=0,dq=0;
      for(int q=k+1;q<m;q++) if(v2(mul(v,1u<<q))!=v2(mul(u,1u<<q))){diff=1;dq=q;break;}
      if(diff){ bad++; if(!isbad[k][m][n]){ isbad[k][m][n]=1; badgroups++; if(badgroups<=15) printf("DIFFER k=%d m=%d n=%d: v=%u sends level %d to %d, v=%u sends it to %d\n",k,m,n,u,dq,v2(mul(u,1u<<dq)),v,v2(mul(v,1u<<dq))); } } }
    cnt[k][m][n]++; }
  printf("N=%d: %ld triples (k,m,n) realised, %ld by more than one element, %ld triples where two elements act differently between k and m\n",M,groups,multi,badgroups);
  return 0; }
