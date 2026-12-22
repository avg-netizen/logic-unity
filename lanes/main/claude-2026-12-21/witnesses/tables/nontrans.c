// At large N: elements of level 0 with a(0)=m and a(m)=n visible; group by (m, a(1), n); do the actions on levels 2..m-1 agree?
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
int M; uint32_t S; uint32_t *off; uint32_t *data; uint8_t *lp;
static inline uint32_t mul(uint32_t a, uint32_t b){ if(a==S) return ((b-1)&(S-1))+1; return data[off[a]+((b-1)&((1u<<lp[a])-1))]; }
static inline int v2(uint32_t x){ if(x==S) return M; return __builtin_ctz(x); }
int main(int argc,char**argv){ M=atoi(argv[1]); S=1u<<M; off=malloc((size_t)(S+1)*4); lp=calloc(S+1,1);
  size_t cap=(size_t)S*6, used=0; data=malloc(cap*4);
  for(uint32_t a=S-1;a>=1;a--){ off[a]=used; uint32_t cur=a+1; uint32_t len=0;
    for(;;){ if(used==cap){cap=cap*3/2; data=realloc(data,cap*4);} data[used++]=cur; len++; if(cur==S)break; cur=mul(cur,a+1);} int l=0; while((1u<<l)<len)l++; lp[a]=l; }
  fprintf(stderr,"table built, %zu entries\n",used);
  // groups keyed by (m,a1,n): store first vector, count, flag
  static long cnt[32][32][32]; static char vec[32][32][32][64]; static char diff[32][32][32];
  long vis=0;
  for(uint32_t v=1;v<S;v+=2){ int m=v2(mul(v,1)); if(m>=M||m<3) continue; int n=v2(mul(v,1u<<m)); if(n>=M) continue; vis++;
    int a1=v2(mul(v,2)); char buf[64]; int o=0; for(int q=2;q<m;q++) o+=sprintf(buf+o,"%d ",v2(mul(v,1u<<q)));
    if(a1>=32) continue; if(cnt[m][a1][n]==0) strcpy(vec[m][a1][n],buf); else if(strcmp(vec[m][a1][n],buf)) diff[m][a1][n]=1; cnt[m][a1][n]++; }
  printf("N=%d: %ld odd elements with a(0)=m>=3 and a(m) visible\n",M,vis);
  long groups=0,nontr=0,bad=0;
  for(int m=3;m<M;m++)for(int a1=0;a1<32;a1++)for(int n=0;n<M;n++) if(cnt[m][a1][n]){ groups++; int tr=(a1==m+1); if(!tr){ nontr++; if(nontr<=25) printf("  non-translation: 0->%d, 1->%d, %d->%d: levels 2..%d go to [%s] x%ld%s\n",m,a1,m,n,m-1,vec[m][a1][n],cnt[m][a1][n],diff[m][a1][n]?"  DISAGREE":""); }
      if(diff[m][a1][n]){ bad++; printf("  DISAGREE group m=%d a1=%d n=%d\n",m,a1,n);} }
  printf("groups (m,a(1),n): %ld, of which not translations: %ld, with two different actions: %ld\n",groups,nontr,bad);
  return 0; }
