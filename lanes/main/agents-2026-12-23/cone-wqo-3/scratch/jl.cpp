// law J: a row jumped by a row i = N a or S t a is N h with h a row K and a in the block of h (F h, or S h z with z in the block)
#include "base.h"
#include <random>
long bad=0,jump=0; 
void chk(const P&p){ int n=p.size(); vector<char> k(n+1); vector<int> x(n+1,0),y(n+1,0),pt(n+1,0); string s; for(int i=1;i<=n;i++){ string w=shp(p[i-1],i); s+=w+" "; k[i]=w[0]; if(w.size()>1)sscanf(w.c_str()+1,"%d,%d",&x[i],&y[i]); pt[i]=w[0]=='R'?2:w[0]=='S'?y[i]:(w[0]=='B'||w[0]=='V')?i-1:x[i]; }
 function<bool(int,int)> H=[&](int h,int a){ return k[a]=='F'&&x[a]==h||k[a]=='S'&&x[a]==h&&H(h,y[a]); };
 for(int i=3;i<=n;i++)if(k[i]=='N'||k[i]=='S')for(int r=pt[i]+1;r<i;r++)if(pt[r]<pt[i]){ jump++; if(!(k[r]=='N'&&k[x[r]]=='K'&&H(x[r],pt[i]))){ if(bad++<5)printf("bad (%d,%d) %s\n",i,r,s.c_str()); } } }
int main(int c,char**v){ L=atoi(v[1]); long N=atol(v[2]); P st=getenv("START")?parse(getenv("START")):fam(L); P p=st; long m=0; if(!N){ for(;;){ int cc=casev(p); chk(p); m++; if(!cc)break; p=nxt(p,cc);} }
 else { mt19937 rng(atoi(v[3])); int cut=atoi(v[4]); for(;m<N;m++){ int cc=casev(p); if(!cc||(int)p.size()<9){p=st;continue;} chk(p); if((int)rng()%100<cut)p.resize(p.size()-1-rng()%min<int>(6,p.size()-6)); else p=nxt(p,cc);} }
 printf("L %d states %ld jumps %ld bad %ld\n",L,m,jump,bad); }
