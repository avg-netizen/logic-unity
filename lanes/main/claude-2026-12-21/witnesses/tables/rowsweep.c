// Row-level sweep: does the least witness of a row give the least image of an extra point?
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
int M; uint32_t S; uint32_t **row; uint8_t *lp; uint8_t **act;
static inline uint32_t mul(uint32_t a, uint32_t b){ if(a==S) return ((b-1)&(S-1))+1; return row[a][(b-1)&((1u<<lp[a])-1)]; }
static inline int v2(uint32_t x){ if(x==S) return M; return __builtin_ctz(x); }
int cap,K,NMAX; long rows_tested=0, cases=0, varying=0, bad=0;
int ok(uint32_t v,const int*p,int n){ for(int i=0;i+K<n;i++) if(act[v][p[i]]!=p[i+K]) return 0; return 1; }
uint32_t least(const int*p,int n){ int mx=p[n-1]; uint32_t lim=1u<<(mx+1), st=1u<<p[0]; for(uint32_t v=st;v<lim;v+=2*st) if(ok(v,p,n)) return v; return 0; }
void test(const int*p,int n){
  rows_tested++;
  int mx=p[n-1]; uint32_t lim=1u<<(mx+1), st=1u<<p[0]; uint32_t det=least(p,n);
  for(int i=0;i+K+1<n;i++) for(int q=p[i]+1;q<p[i+1];q++){
    cases++; int idet=act[det][q]; int imin=idet; uint32_t vmin=det; int vary=0;
    for(uint32_t v=st;v<lim;v+=2*st) if(ok(v,p,n)){ int im=act[v][q]; if(im!=idet) vary=1; if(im<imin){imin=im;vmin=v;} }
    if(vary) varying++;
    if(imin<idet){ bad++; if(bad<=12){ printf("COUNTER stride %d pins [",K); for(int t=0;t<n;t++) printf("%d%s",p[t],t+1<n?",":""); printf("] request %d: least witness %u gives %d, witness %u gives %d\n",q,det,idet,vmin,imin);} }
  }
}
void dfs(int*p,int n){
  if(n>=1 && least(p,n)==0) return;
  if(n>=K+2) test(p,n);
  if(n==NMAX) return;
  for(int c=(n?p[n-1]+1:0);c<=cap;c++){ p[n]=c; dfs(p,n+1); }
}
int main(int argc,char**argv){
  cap=atoi(argv[1]); NMAX=atoi(argv[2]); M=cap+1; S=1u<<M;
  row=calloc(S+1,sizeof(uint32_t*)); lp=calloc(S+1,1);
  for(uint32_t a=S-1;a>=1;a--){ uint32_t c=4,len=0; uint32_t*r=malloc(c*4); uint32_t cur=a+1;
    for(;;){ if(len==c){c*=2;r=realloc(r,c*4);} r[len++]=cur; if(cur==S)break; cur=mul(cur,a+1);} row[a]=r; int l=0; while((1u<<l)<len)l++; lp[a]=l; }
  act=malloc((size_t)S*sizeof(uint8_t*)); for(uint32_t v=1;v<S;v++){ act[v]=malloc(M); for(int i=0;i<M;i++) act[v][i]=v2(mul(v,1u<<i)); }
  for(K=1;K<=3;K++){ rows_tested=cases=varying=bad=0; int p[8]; dfs(p,0);
    printf("cap %d stride %d, rows up to %d pins: %ld rows with a witness, %ld (row,request) cases, %ld where witnesses disagree on the image, %ld counterexamples\n",cap,K,NMAX,rows_tested,cases,varying,bad); }
  return 0;
}
