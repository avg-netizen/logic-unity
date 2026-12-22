#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
int M; uint32_t S; uint32_t **row; uint8_t *lp;
static inline uint32_t mul(uint32_t a, uint32_t b){ if(a==S) return ((b-1)&(S-1))+1; return row[a][(b-1)&((1u<<lp[a])-1)]; }
static inline int v2(uint32_t x){ if(x==S) return M; return __builtin_ctz(x); }
int main(int argc,char**argv){ M=atoi(argv[1]); int K=atoi(argv[2]), MM=atoi(argv[3]); S=1u<<M; row=calloc(S+1,sizeof(uint32_t*)); lp=calloc(S+1,1);
  for(uint32_t a=S-1;a>=1;a--){ uint32_t c=4,len=0; uint32_t*r=malloc(c*4); uint32_t cur=a+1;
    for(;;){ if(len==c){c*=2;r=realloc(r,c*4);} r[len++]=cur; if(cur==S)break; cur=mul(cur,a+1);} row[a]=r; int l=0; while((1u<<l)<len)l++; lp[a]=l; }
  // distinct action vectors on levels K..MM for elements with level K and a(K)=MM
  char seen[4096][64]; long cnt[4096]; uint32_t first[4096]; int ns=0;
  for(uint32_t v=1;v<S;v++){ if(v2(v)!=K) continue; if(v2(mul(v,1u<<K))!=MM) continue; char buf[64]; int o=0; for(int q=K;q<=MM;q++) o+=sprintf(buf+o,"%d ",v2(mul(v,1u<<q)));
    int f=-1; for(int i=0;i<ns;i++) if(!strcmp(seen[i],buf)){f=i;break;} if(f<0){ f=ns++; strcpy(seen[f],buf); cnt[f]=0; first[f]=v; } cnt[f]++; }
  printf("N=%d, elements of level %d sending it to %d: action on levels %d..%d (value %d means at or above the cap)\n",M,K,MM,K,MM,M);
  for(int i=0;i<ns;i++) printf("  %s  x%ld (least element %u)\n",seen[i],cnt[i],first[i]);
  return 0; }
