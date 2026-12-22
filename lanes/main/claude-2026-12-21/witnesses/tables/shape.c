// Suitable-row shape (A,B,roof), |A|=|B|=l, stride l: A->B, B[0]->roof. Requests strictly between last A and first B.
// Question: does the least witness give the pointwise least reply vector? Here single requests and pairs.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
int M; uint32_t S; uint32_t **row; uint8_t *lp; uint8_t **act; int cap,L;
static inline uint32_t mul(uint32_t a, uint32_t b){ if(a==S) return ((b-1)&(S-1))+1; return row[a][(b-1)&((1u<<lp[a])-1)]; }
static inline int v2(uint32_t x){ if(x==S) return M; return __builtin_ctz(x); }
long rows_ok=0,cases=0,vary=0,bad=0;
int okv(uint32_t v,const int*p,int n){ for(int i=0;i+L<n;i++) if(act[v][p[i]]!=p[i+L]) return 0; return 1; }
uint32_t least(const int*p,int n){ int mx=p[n-1]; uint32_t lim=1u<<(mx+1), st=1u<<p[0]; for(uint32_t v=st;v<lim;v+=2*st) if(okv(v,p,n)) return v; return 0; }
void test(const int*p){ int n=2*L+1; rows_ok++; int mx=p[n-1]; uint32_t lim=1u<<(mx+1), st=1u<<p[0]; uint32_t det=least(p,n);
  for(int q=p[L-1]+1;q<p[L];q++){ cases++; int idet=act[det][q], imin=idet; uint32_t vm=det; int va=0;
    for(uint32_t v=st;v<lim;v+=2*st) if(okv(v,p,n)){ int im=act[v][q]; if(im!=idet) va=1; if(im<imin){imin=im;vm=v;} }
    vary+=va; if(imin<idet){ bad++; if(bad<=25){ printf("COUNTER l=%d pins [",L); for(int t=0;t<n;t++) printf("%d%s",p[t],t+1<n?",":""); printf("] request %d: least witness %u -> %d, witness %u -> %d\n",q,det,idet,vm,imin);} } } }
void dfs(int*p,int n){ if(n>=1 && least(p,n)==0) return; if(n==2*L+1){ test(p); return; } for(int c=(n?p[n-1]+1:0);c<=cap;c++){ p[n]=c; dfs(p,n+1);} }
int main(int argc,char**argv){ cap=atoi(argv[1]); M=cap+1; S=1u<<M;
  row=calloc(S+1,sizeof(uint32_t*)); lp=calloc(S+1,1);
  for(uint32_t a=S-1;a>=1;a--){ uint32_t c=4,len=0; uint32_t*r=malloc(c*4); uint32_t cur=a+1;
    for(;;){ if(len==c){c*=2;r=realloc(r,c*4);} r[len++]=cur; if(cur==S)break; cur=mul(cur,a+1);} row[a]=r; int l=0; while((1u<<l)<len)l++; lp[a]=l; }
  act=malloc((size_t)S*sizeof(uint8_t*)); for(uint32_t v=1;v<S;v++){ act[v]=malloc(M); for(int i=0;i<M;i++) act[v][i]=v2(mul(v,1u<<i)); }
  for(L=2;L<=3;L++){ rows_ok=cases=vary=bad=0; int p[16]; dfs(p,0);
    printf("cap %d, l=%d: %ld rows (A,B,roof) with a witness, %ld (row,request) cases, %ld where witnesses disagree on the reply, %ld counterexamples\n",cap,L,rows_ok,cases,vary,bad); }
  return 0; }
