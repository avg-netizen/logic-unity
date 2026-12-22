// WITNESSES on all exported small completion steps.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#define MP 16
int M; uint32_t S; uint32_t **row; uint8_t *lp; uint8_t **act; int cap;
static inline uint32_t mul(uint32_t a, uint32_t b){ if(a==S) return ((b-1)&(S-1))+1; return row[a][(b-1)&((1u<<lp[a])-1)]; }
static inline int v2(uint32_t x){ if(x==S) return M; return __builtin_ctz(x); }
typedef struct { int n; int idx[MP]; int k; } Row;
typedef struct { int n; Row r[MP]; int pts; } Pat;
long witness(const Row*r,const int*xs,int len){
  int p[MP],n=0; for(int i=0;i<r->n;i++) if(r->idx[i]<len) p[n++]=xs[r->idx[i]];
  if(n==0) return -1;
  int mx=p[n-1]; uint32_t lim=1u<<(mx+1), st=1u<<p[0];
  for(uint32_t v=st; v<lim; v+=2*st){ int ok=1; for(int i=0;i+r->k<n;i++) if(act[v][p[i]]!=p[i+r->k]){ok=0;break;} if(ok) return v; }
  return 0;
}
int *ub=NULL; int (*out)[MP]; int nout,capout; int found_stop=0, stop_first=0;
void dfs(const Pat*P,int*xs,int len){
  if(stop_first && found_stop) return;
  for(int i=0;i<P->n;i++){ if(witness(&P->r[i],xs,len)==0) return; }
  if(len==P->pts){ if(stop_first){ if(memcmp(xs,ub,P->pts*sizeof(int))!=0){ found_stop=1; memcpy(out[0],xs,MP*sizeof(int)); } return; }
    if(nout==capout){capout*=2; out=realloc(out,capout*sizeof(*out));} memcpy(out[nout++],xs,MP*sizeof(int)); return; }
  int lo = len? xs[len-1]+1 : 0; int hi = ub? ub[len] : cap;
  for(int c=lo;c<=hi;c++){ xs[len]=c; dfs(P,xs,len+1); if(stop_first&&found_stop) return; }
}
int admitted(const Pat*P,const int*xs){ for(int i=1;i<P->pts;i++) if(xs[i-1]>=xs[i]) return 0; for(int i=0;i<P->n;i++) if(witness(&P->r[i],xs,P->pts)<=0) return 0; return 1; }
int below(const int*y,const int*x,int n){ for(int i=0;i<n;i++) if(y[i]>x[i]) return 0; return 1; }
void pr(const int*x,int n){ printf("["); for(int i=0;i<n;i++) printf("%d%s",x[i],i+1<n?",":""); printf("]"); }
void parsePat(char*s,Pat*P){ P->n=0; char*save; for(char*t=strtok_r(s,";",&save);t;t=strtok_r(NULL,";",&save)){ Row*r=&P->r[P->n++]; r->k=atoi(t); char*c=strchr(t,':')+1; r->n=0; while(*c){ r->idx[r->n++]=strtol(c,&c,10); if(*c==',')c++; } } P->pts=P->n+2; }
int cmpi(const void*a,const void*b){return *(int*)a-*(int*)b;}
int main(int argc,char**argv){
  cap=atoi(argv[1]); M=cap+1; S=1u<<M;
  row=calloc(S+1,sizeof(uint32_t*)); lp=calloc(S+1,1);
  for(uint32_t a=S-1;a>=1;a--){ uint32_t c=4,len=0; uint32_t*r=malloc(c*4); uint32_t cur=a+1;
    for(;;){ if(len==c){c*=2;r=realloc(r,c*4);} r[len++]=cur; if(cur==S)break; cur=mul(cur,a+1);} row[a]=r; int l=0; while((1u<<l)<len)l++; lp[a]=l; }
  act=malloc((size_t)S*sizeof(uint8_t*)); for(uint32_t v=1;v<S;v++){ act[v]=malloc(M); for(int i=0;i<M;i++) act[v][i]=v2(mul(v,1u<<i)); }
  capout=4096; out=malloc(capout*sizeof(*out));
  char *line=NULL; size_t ln=0; long ncase=0,nwith=0,nmin=0,nbad=0,nnotadm=0,nclip=0; FILE*f=fopen(argv[2],"r");
  while(getline(&line,&ln,f)>0){ if(!strchr(line,'|')) continue; char*orig=strdup(line); orig[strcspn(orig,"\n")]=0;
    char*a=line; char*b=strstr(a," | "); *b=0; b+=3; char*c=strstr(b," | "); *c=0; c+=3; char*d=strstr(c," | "); *d=0; d+=3; d[strcspn(d,"\n")]=0;
    Pat P,Q; parsePat(a,&P); int k=atoi(b); int req[MP],nr=0; { char*t=c; while(*t){ req[nr++]=strtol(t,&t,10); if(*t==',')t++; } } parsePat(d,&Q);
    ncase++; int xs[MP]; ub=NULL; stop_first=0; nout=0; dfs(&P,xs,0); if(nout==0){ free(orig); continue; } nwith++;
    int nP=nout; int (*PC)[MP]=malloc(nP*sizeof(*PC)); memcpy(PC,out,nP*sizeof(*PC));
    for(int i=0;i<nP;i++){ int min=1; for(int j=0;j<nP;j++) if(j!=i&&below(PC[j],PC[i],P.pts)){min=0;break;} if(!min) continue; nmin++;
      int*x=PC[i]; long w=witness(&P.r[k],x,P.pts); int y[MP]; int clipped=0; for(int t=0;t<P.pts;t++) y[t]=x[t];
      for(int t=0;t<nr;t++){ int im=act[w][x[req[t]]]; if(im>=M) clipped=1; y[P.pts+t]=im; }
      if(clipped){ nclip++; continue; }
      qsort(y,Q.pts,sizeof(int),cmpi);
      if(Q.pts!=P.pts+nr || !admitted(&Q,y)){ nnotadm++; if(nnotadm<=5){ printf("NOTADM %s x=",orig); pr(x,P.pts); printf(" y="); pr(y,P.pts+nr); printf("\n"); } continue; }
      ub=y; stop_first=1; found_stop=0; int zs[MP]; dfs(&Q,zs,0); ub=NULL; stop_first=0;
      if(found_stop){ nbad++; if(nbad<=40){ printf("COUNTER %s\n   x=",orig); pr(x,P.pts); printf(" det witness %ld  y=",w); pr(y,Q.pts); printf("  smaller admitted "); pr(out[0],Q.pts); printf("\n"); } }
    }
    free(PC); free(orig);
  }
  printf("cap %d: %ld cases, %ld with an admitted chart within cap, %ld minimal charts tested, %ld lifts clipped, %ld lifts not admitted, %ld counterexamples\n",cap,ncase,nwith,nmin,nclip,nnotadm,nbad);
  return 0;
}
