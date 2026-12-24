// (functions from third-one-call/scratch/pre.cpp) near.cpp N FIX THREADS OUT [MAXR MAXS [TAPE]]: all valid tapes with N rows (row 3 = (0,1,2,3,4) if FIX=1; the first rows = TAPE if it is given).  Each tape is settled: dropped last rows and transient calls until a limit
// row stands at the end (caps: MAXR rows, MAXS steps).  A limit tape is kept if it passes `cand`.  Output: every settled tape
// that is kept, with the number of tapes that lead to it and one source.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
#include <map>
#include <unordered_map>
#include <thread>
#include <mutex>
#include <atomic>
#include <algorithm>
using namespace std;
typedef vector<int> Row; struct R{Row s;int l;}; typedef vector<R> Pat;
static int MAXR=90,MAXS=400;
static inline int fe(const Row&t,int k){int i=(int)t.size()-k; if(i<0)i=0; return i<(int)t.size()?t[i]:0;}
static bool ap(const Row&s,const Row&t,int l,Row&o){
  int a=fe(t,l+2),b=fe(t,l+1),h=t.empty()?0:t[0],z=fe(t,2); if((int)t.size()<l+2||a==0)return false; o.clear();
  for(int x:s){ if(b<x)return false; if(x<h)o.push_back(x); else if(x<a){int i=0,n=t.size();while(i<n&&t[i]!=x)i++; if(i==n)return false; o.push_back(i+l<n?t[i+l]:0);} else o.push_back(z+x-a);} return true;}
static bool copied(const Pat&p,Pat&q){ if(p.size()==2)return false; const R&t=p.back(); if((int)t.s.size()<t.l+2)return false; int a=fe(t.s,t.l+2),b=fe(t.s,t.l+1); if(a<1)return false;
  q.assign(p.begin(),p.end()-1); for(int i=a-1;i<a-1+(b-a)&&i<(int)p.size();i++){R r;r.l=p[i].l; if(!ap(p[i].s,t.s,t.l,r.s))return false; q.push_back(r);} return true;}
static bool suit(const Row&s){return s.size()>3&&s.size()%2==1;}
static void fullcomp(Pat&p,int i){ if(i-1>=(int)p.size())return; Row s=p[i-1].s;int l=p[i-1].l; int lo=l-1<(int)s.size()?s[max(l-1,0)]:0,x=l<(int)s.size()?s[l]:0; vector<int>c;int f=x; 
  while(true){c.push_back(x); if(f==0||!(lo<x))break; f--; x=(x-1>=0&&x-1<(int)p.size())?fe(p[x-1].s,3):0;}
  if(c.size()<=2)return; vector<int>T(c.begin()+1,c.end()-1); sort(T.begin(),T.end()); int u=T.size();
  Pat q(p.begin(),p.begin()+i-1); for(int r=0;r<=u;r++){int k=min(r+1,u);R w;w.s.assign(s.begin(),s.begin()+l);w.s.insert(w.s.end(),T.begin(),T.begin()+k);w.s.insert(w.s.end(),s.begin()+l,s.end()-1);
    int cnt=r<u?r+1:u+1; for(int j=0;j<cnt;j++)w.s.push_back(i+1+j); w.l=r<u?l+r+1:l+u; q.push_back(w);}
  for(size_t j=i;j<p.size();j++){R w=p[j];for(int&y:w.s)if(i<y)y+=u; q.push_back(w);} p.swap(q);}
static void completeM(Pat&q){vector<int>ks;for(int k=(int)q.size()-1;k>=0;k--)if(suit(q[k].s))ks.push_back(k); for(int k:ks)fullcomp(q,k+1);}
static bool pre(const Row&s){return s.size()>=3&&s[0]==0&&s[1]==1&&s[2]==2;}
static string str(const Pat&p);
// 0 zero, 1 successor, 2 limit, 3 cap
static int settle(Pat&p,int&steps){Pat q;steps=0;while(true){ if(p.size()==2)return 0; if((int)p.size()>MAXR||steps>MAXS)return 3; steps++; 
  if(!copied(p,q)){p.pop_back();continue;} const R&t=p.back(); if(pre(t.s)&&t.s.size()==6&&t.l==3)return 2; if(pre(t.s)&&t.s.size()==5)return 1; completeM(q);p.swap(q);} }
static bool shell(const R&r,int h){ // entries >= h, or 0,1,2 then entries >= h with the step condition of Shell
  bool all=true;for(int x:r.s)if(x<h){all=false;break;} if(all)return true; if(!pre(r.s))return false; for(size_t i=3;i<r.s.size();i++)if(r.s[i]<h)return false; int z=(int)r.s.size()-3;
  return (z==2&&r.l==2)||(z==3&&r.l==3)||(r.l>=3&&r.l+2<=z);}
static bool isPointer(const Pat&k){int n=k.size(); const R&t=k.back(); if(n<4||!(pre(t.s)&&t.s.size()==6&&t.l==3&&t.s[3]==3))return false; for(int i=2;i<n-1;i++)if(!shell(k[i],3))return false; return true;}
static string str(const Pat&p){string o;for(auto&r:p){o+='(';for(size_t i=0;i<r.s.size();i++){if(i)o+=',';o+=to_string(r.s[i]);}o+=')';if(r.s.size()%2==0&&r.s.size()>4)o+='/'+to_string(r.l);}return o;}
static vector<R> rowsAt(int i){vector<R>v;for(int m=1;m<(1<<i);m++){Row s;for(int x=0;x<i;x++)if(m>>x&1)s.push_back(x);s.push_back(i);s.push_back(i+1);int n=s.size();
  if(n%2==1)v.push_back({s,(n-1)/2});else if(n==4)v.push_back({s,1});else{v.push_back({s,n/2});v.push_back({s,n/2-1});}}return v;}

// seven N THREADS: all valid tapes P with N rows, not under rule 4, whose call Q starts with the stem and whose other rows have the shape of rows of linked blocks
// (all entries >= 3 and at least step+2 of them, or (0,1,2,a,n,n+1)/3 with a >= 3; `Linked`), Q with at least 6 rows. Output: Q, number of rows of the plain copy, one P. The class test is done after that in Lean (Cls.lean).
#include <set>
static bool link(const R&r){ if(r.s[0]>=3)return (int)r.s.size()>=r.l+2; return pre(r.s)&&r.s.size()==6&&r.l==3&&r.s[3]>=3;}
int main(int a,char**v){ int N=atoi(v[1]),T=atoi(v[2]); vector<vector<R>> RS(14); for(int i=3;i<=N;i++)RS[i]=rowsAt(i);
 vector<Pat> pr{{R{Row{0,1,2},1},R{Row{0,1,2,3},1}}}; for(int i=3;i<N;i++){vector<Pat> n; for(auto&p:pr)for(auto&r:RS[i]){Pat q=p;q.push_back(r);n.push_back(q);} pr.swap(n);}
 mutex m; map<string,pair<int,string>> out; atomic<size_t> next{0}; atomic<long> cnt{0}; const string stem="(0,1,2)(0,1,2,3)(0,1,2,3,4)"; vector<thread> th;
 for(int t=0;t<T;t++)th.emplace_back([&]{ size_t i; while((i=next++)<pr.size()){ Pat P=pr[i]; P.push_back({}); for(auto&r:RS[N]){ P[N-1]=r; cnt++; Pat z; int plain; if(!copied(P,z)){z=pr[i];plain=0;} else { if(pre(r.s)&&((r.s.size()==6&&r.l==3)))continue; if(pre(r.s)&&r.s.size()==5){z=pr[i];plain=0;} else {plain=z.size(); completeM(z);} }
   if(z.size()<6)continue; Pat h(z.begin(),z.begin()+3); if(str(h)!=stem)continue; bool ok=true; for(size_t k=3;k<z.size();k++)if(!link(z[k])){ok=false;break;} if(!ok)continue; lock_guard<mutex> g(m); auto&e=out[str(z)]; if(e.second.empty()||plain<e.first)e={plain,str(P)}; } } });
 for(auto&x:th)x.join(); fprintf(stderr,"p %d: %ld valid tapes, %zu calls of linked shape\n",N,cnt.load(),out.size()); for(auto&x:out)printf("%s | %d | %s\n",x.first.c_str(),x.second.first,x.second.second.c_str()); }
