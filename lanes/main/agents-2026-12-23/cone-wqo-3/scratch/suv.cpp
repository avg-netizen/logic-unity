// tapes that end with V, below C: where does SU fail (offset i, kinds)?
#define NOMAIN
#define NOMAIN2
#include "su.cpp"
int main(int c,char**v){ L=atoi(v[1]); long N=atol(v[2]); mt19937 rng(atoi(v[3])); int cut=atoi(v[4]); int mn=atoi(v[5]); P start=getenv("START")?parse(getenv("START")):fam(L); if((int)start.size()>L)start.resize(L); P p=start; map<string,long> cnt; map<string,string> ex; set<string> seen;
 for(long st=0;st<N;st++){ int cc=casev(p); if(cc==0||(int)p.size()<mn){p=start;continue;} T t=mk(p);
  if(t.v&&seen.insert(t.s).second){ vector<int> d(t.n+1,0); for(int i=3;i<=t.n;i++)d[i]=d[t.pt[i]]+1; auto l=[&](int i){return num(t,i);};
   for(int a=3;a<=t.n;a++)for(int q=a+1;q<=t.n;q++){ if(d[q]<d[a])break; if(l(a)>l(q)||l(a)==0)continue; bool ok=true; int r=t.pt[q]; while(r>a&&ok){ if(l(r)<l(a))ok=false; r=t.pt[r]; } if(!ok)continue;
     for(int i=1;q+i<=t.n;i++){ if(d[q+i]<=d[q])break; int da=d[a+i]-d[a],dq=d[q+i]-d[q]; if(da==dq&&l(a+i)==l(q+i))continue; if(dq>da||(dq==da&&l(q+i)>l(a+i))){ string k="fail i="+to_string(i)+(q+i==t.n?" V ":" other ")+(l(a)<l(q)?"less":"equal")+(q+1==t.n?" q=n-1":" q<n-1"); if(!cnt[k]++||ex[k].size()>t.s.size())ex[k]=t.s; } break; } } }
  if((int)rng()%100<cut)p.resize(p.size()-1-rng()%min<int>(6,p.size()-6)); else p=nxt(p,cc);} printf("V tapes %zu\n",seen.size()); for(auto&x:cnt)printf("%s %ld  %s\n",x.first.c_str(),x.second,ex[x.first].c_str()); }
