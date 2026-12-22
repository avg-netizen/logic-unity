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
  static long cnt[32][32]; static int nmin[32][32],nmax[32][32]; static char vec[32][32][96]; static int same[32][32];
  for(uint32_t v=1;v<S;v+=2){ int m=v2(mul(v,1)); if(m>=M) continue; int n=v2(mul(v,1u<<m)); if(n>=M) continue;
    char buf[96]; int o=0; for(int q=1;q<m;q++) o+=sprintf(buf+o,"%d ",v2(mul(v,1u<<q))-m);
    if(cnt[m][0]==0){ strcpy(vec[m][0],buf); same[m][0]=1; nmin[m][0]=nmax[m][0]=n; } else { if(strcmp(vec[m][0],buf)) same[m][0]=0; if(n<nmin[m][0])nmin[m][0]=n; if(n>nmax[m][0])nmax[m][0]=n; }
    cnt[m][0]++; }
  printf("N=%d, odd elements a with a(0)=m and a(m)=n both visible:\n",M);
  for(int m=1;m<M;m++) if(cnt[m][0]) printf("  m=%d: %ld elements, n from %d to %d, action on levels 1..m-1 minus m: [%s] %s\n",m,cnt[m][0],nmin[m][0],nmax[m][0],vec[m][0],same[m][0]?"(same for all n)":"(varies with n)");
  return 0; }
