// WITNESSES first test. Laver table A_M, levels = 2-adic valuation, row witnesses = least v.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
int M; uint32_t S; uint32_t **row; uint8_t *lp;
static inline uint32_t mul(uint32_t a, uint32_t b){ if(a==S) return ((b-1)&(S-1))+1; return row[a][(b-1)&((1u<<lp[a])-1)]; }
static inline int v2(uint32_t x){ if(x==S) return M; return __builtin_ctz(x); }
uint8_t **act; // act[v][i], v in 1..S-1
typedef struct { int n; int idx[8]; int k; } Row;
// witness for row r on chart xs restricted to indices < len; returns least v or 0. (-1 if empty pins)
long witness(const Row*r,const int*xs,int len){
  int p[8],n=0; for(int i=0;i<r->n;i++) if(r->idx[i]<len) p[n++]=xs[r->idx[i]];
  if(n==0) return -1;
  int mx=0; for(int i=0;i<n;i++) if(p[i]>mx) mx=p[i];
  uint32_t lim=1u<<(mx+1); // N_r = mx+1, v ranges 1..2^N_r (v=2^N_r has sig N_r != p0)
  if(p[0]>=mx+1) return 0;
  uint32_t step=1u<<p[0];
  for(uint32_t v=step; v<lim; v+=2*step){ // v2(v)==p[0]
    int ok=1; for(int i=0;i+r->k<n;i++){ if(act[v][p[i]]!=p[i+r->k]){ok=0;break;} }
    if(ok) return v;
  }
  return 0;
}
int cap;
typedef struct { int n; Row r[8]; int pts; } Pat;
int **out; int nout, capout;
void dfs(const Pat*P,int*xs,int len){
  for(int i=0;i<P->n;i++){ long w=witness(&P->r[i],xs,len); if(w==0) return; }
  if(len==P->pts){ if(nout==capout){capout*=2; out=realloc(out,capout*sizeof(int*));} out[nout]=malloc(8*sizeof(int)); memcpy(out[nout],xs,8*sizeof(int)); nout++; return; }
  int lo = len? xs[len-1]+1 : 0;
  for(int c=lo;c<=cap;c++){ xs[len]=c; dfs(P,xs,len+1); }
}
int admitted(const Pat*P,const int*xs){ for(int i=1;i<P->pts;i++) if(xs[i-1]>=xs[i]) return 0; for(int i=0;i<P->n;i++) if(witness(&P->r[i],xs,P->pts)<=0) return 0; return 1; }
int below(const int*y,const int*x,int n){ for(int i=0;i<n;i++) if(y[i]>x[i]) return 0; return 1; }
void pr(const int*x,int n){ printf("["); for(int i=0;i<n;i++) printf("%d%s",x[i],i+1<n?",":""); printf("]"); }
Row mk(int n,const int*idx,int k){ Row r; r.n=n; r.k=k; for(int i=0;i<n;i++) r.idx[i]=idx[i]; return r; }
int main(int argc,char**argv){
  cap=atoi(argv[1]); M=cap+1; S=1u<<M;
  row=calloc(S+1,sizeof(uint32_t*)); lp=calloc(S+1,1);
  for(uint32_t a=S-1;a>=1;a--){ uint32_t c=4,len=0; uint32_t*r=malloc(c*4); uint32_t cur=a+1;
    for(;;){ if(len==c){c*=2;r=realloc(r,c*4);} r[len++]=cur; if(cur==S)break; cur=mul(cur,a+1);} row[a]=r; int l=0; while((1u<<l)<len)l++; lp[a]=l; }
  act=malloc((size_t)S*sizeof(uint8_t*)); for(uint32_t v=1;v<S;v++){ act[v]=malloc(M); for(int i=0;i<M;i++) act[v][i]=v2(mul(v,1u<<i)); }
  Pat P,Q; int a0[]={0,1,2},a1[]={0,1,2,3},a2[]={0,1,2,3,4},a3[]={0,1,3,4,5},b3[]={0,1,2,3,4,5},b4[]={0,1,2,3,4,5,6};
  P.n=4; P.pts=6; P.r[0]=mk(3,a0,1); P.r[1]=mk(4,a1,1); P.r[2]=mk(5,a2,2); P.r[3]=mk(5,a3,2);
  Q.n=5; Q.pts=7; Q.r[0]=mk(3,a0,1); Q.r[1]=mk(4,a1,1); Q.r[2]=mk(5,a2,2); Q.r[3]=mk(6,b3,3); Q.r[4]=mk(7,b4,3);
  int xs[8]={0};
  capout=1024; out=malloc(capout*sizeof(int*)); nout=0; dfs(&P,xs,0); int **PC=out; int nP=nout;
  capout=1024; out=malloc(capout*sizeof(int*)); nout=0; dfs(&Q,xs,0); int **QC=out; int nQ=nout;
  printf("cap %d: admitted P-charts %d, Q-charts %d\n",cap,nP,nQ);
  // minimal fronts within cap
  printf("minimal P-charts:\n");
  for(int i=0;i<nP;i++){ int min=1; for(int j=0;j<nP;j++) if(j!=i && below(PC[j],PC[i],6)){min=0;break;} if(!min) continue;
    int*x=PC[i]; pr(x,6);
    long w=witness(&P.r[3],x,6); int img=act[w][x[2]];
    int y[8]; for(int t=0;t<5;t++) y[t]=x[t]; y[5]=img; y[6]=x[5];
    printf("  row-3 witness v=%ld, image of request x2=%d is %d; lift ",w,x[2],img); pr(y,7);
    int adm=admitted(&Q,y); printf(" admitted=%d;",adm);
    // all lifts with same old coordinates
    printf(" admitted inserted values:"); int least=-1; for(int c=x[4]+1;c<x[5];c++){ int z[8]; memcpy(z,y,sizeof(z)); z[5]=c; if(admitted(&Q,z)){ printf(" %d",c); if(least<0) least=c; } }
    // minimality of y among all Q charts within cap
    int ymin=1; for(int j=0;j<nQ;j++) if(below(QC[j],y,7) && memcmp(QC[j],y,7*sizeof(int))!=0){ ymin=0; printf(" | smaller Q-chart "); pr(QC[j],7); break; }
    printf(" | lift minimal=%d\n",ymin);
  }
  printf("minimal Q-charts and their projections (drop index 5):\n");
  for(int i=0;i<nQ;i++){ int min=1; for(int j=0;j<nQ;j++) if(j!=i && below(QC[j],QC[i],7)){min=0;break;} if(!min) continue;
    int*y=QC[i]; pr(y,7); int x[8]; for(int t=0;t<5;t++) x[t]=y[t]; x[5]=y[6];
    int adm=admitted(&P,x); int pmin=1; for(int j=0;j<nP;j++) if(below(PC[j],x,6) && memcmp(PC[j],x,6*sizeof(int))!=0){pmin=0;break;}
    printf("  projection "); pr(x,6); printf(" admitted=%d minimal=%d\n",adm,pmin); }
  return 0;
}
