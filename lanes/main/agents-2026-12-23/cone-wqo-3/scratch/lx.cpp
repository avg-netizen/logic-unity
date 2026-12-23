// is the order of the walk (decreasing rank) the lexicographic order of the rows by (depth of references, number)? V counted as K (nc) or above K
#define NOMAIN
#define NOMAIN2
#include "su.cpp"
int main(int c,char**v){ L=atoi(v[1]); long cap=atol(v[2]); P p=getenv("START")?parse(getenv("START")):fam(L); if((int)p.size()>L)p.resize(L);
 vector<int> D0,N0; string s0; long st=0,bad=0,eq=0; while(st<cap){ int cc=casev(p); if(p.size()<3)break; T t=mk(p); vector<int> D(t.n+1,0),N(t.n+1,0); for(int i=3;i<=t.n;i++){D[i]=D[t.pt[i]]+1;N[i]=num(t,i);}
  if(st){ int k=3; int a=s0.size()?D0.size()-1:0,b=t.n; while(k<=a&&k<=b&&D[k]==D0[k]&&N[k]==N0[k])k++; bool less=k>b?k<=a:(k<=a&&(D[k]<D0[k]||(D[k]==D0[k]&&N[k]<N0[k]))); if(!less){ bad++; if(bad<6)printf("NOT LESS at %d: %s THEN %s\n",k,s0.c_str(),t.s.c_str()); } }
  D0=D;N0=N;s0=t.s; st++; if(!cc)break; p=nxt(p,cc); }
 printf("L %d states %ld not decreasing %ld\n",L,st,bad); }
