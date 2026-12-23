// near.cpp N FIX THREADS OUT [MAXR MAXS [TAPE]]: all valid tapes with N rows (row 3 = (0,1,2,3,4) if FIX=1; the first rows = TAPE if it is given).  Each tape is settled: dropped last rows and transient calls until a limit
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
struct Info{long c;string src;};
struct Work{unordered_map<string,Info>keys;long n=0,kinds[4]={0,0,0,0},ptr=0,del=0;};
// some final part D (or all rows after base) with isolated rows, and base ++ D = stem ++ V, V linked and not empty: necessary for an epsilon rank in OrdZ
static bool linked(const R&r,int h){bool hi=true;for(int x:r.s)if(x<h)hi=false; if(hi)return r.l+3<=(int)r.s.size(); if(!(pre(r.s)&&r.s.size()==6&&r.l==3))return false; for(int i=3;i<6;i++)if(r.s[i]<h)return false; return true;}
static bool cand(const Pat&p){int n=p.size(); for(int c=2;c<n-1;c++){ int h=c+1; // rows c.. shifted by c-2: entry x>=3 becomes x-(c-2)
    const R&t=p[c]; if(!(pre(t.s)&&t.s.size()==5&&t.l==2&&t.s[3]==h&&t.s[4]==h+1))continue; bool ok=true; for(int i=c+1;i<n&&ok;i++)ok=linked(p[i],h); if(ok)return true;} return false;}
static vector<vector<R>> RS; static int N;
static void leaf(Pat&P,Work&w){w.n++;Pat q; if(!copied(P,q)){w.del++;return;} Pat p=P;int st;int k=settle(p,st);w.kinds[k]++; printf("%d steps %d rows %zu %s\n",k,st,p.size(),str(P).c_str()); if(k!=2)return;
  if(!cand(p)){w.ptr++;return;}
  string s=str(p);auto it=w.keys.find(s);if(it==w.keys.end())w.keys[s]={1,str(P)};else it->second.c++;}
static void rec(Pat&P,Work&w){if((int)P.size()==N){leaf(P,w);return;} for(auto&r:RS[P.size()+1]){P.push_back(r);rec(P,w);P.pop_back();}}
int main(int c,char**v){N=atoi(v[1]);int fix=atoi(v[2]),T=atoi(v[3]);if(c>5)MAXR=atoi(v[5]);if(c>6)MAXS=atoi(v[6]);RS.resize(N+1);for(int i=3;i<=N;i++)RS[i]=rowsAt(i);
  if(fix){vector<R>k;for(auto&r:RS[3])if(r.s==Row{0,1,2,3,4})k.push_back(r);RS[3]=k;}
  Pat b={{{0,1,2},1},{{0,1,2,3},1}}; if(c>7){b.clear();for(char*q=v[7];*q;){Row r;q++;while(true){r.push_back(strtol(q,&q,10));if(*q++==')')break;}int l=(r.size()-1)/2;if(*q=='/')l=strtol(q+1,&q,10);b.push_back({r,l});}}
  vector<Pat>jobs={b}; while((int)jobs[0].size()<N-1&&jobs.size()<3000){vector<Pat>nx;for(auto&p:jobs)for(auto&r:RS[p.size()+1]){Pat q=p;q.push_back(r);nx.push_back(q);}jobs=nx;}
  atomic<size_t>next{0};vector<Work>W(T);vector<thread>th;for(int t=0;t<T;t++)th.emplace_back([&,t]{size_t i;while((i=next++)<jobs.size()){Pat p=jobs[i];rec(p,W[t]);}});for(auto&t:th)t.join();
  Work A;for(auto&w:W){A.n+=w.n;A.ptr+=w.ptr;A.del+=w.del;for(int i=0;i<4;i++)A.kinds[i]+=w.kinds[i];for(auto&k:w.keys){auto it=A.keys.find(k.first);if(it==A.keys.end())A.keys[k.first]=k.second;else{it->second.c+=k.second.c;it->second.src=min(it->second.src,k.second.src);}}}
  FILE*f=fopen(v[4],"w");for(auto&k:A.keys)fprintf(f,"%s %ld %s\n",k.first.c_str(),k.second.c,k.second.src.c_str());fclose(f);
  printf("rows %d fix %d: %ld tapes, last row not copyable %ld, settled: zero %ld, successor %ld, limit %ld (of these not kept %ld), caps reached %ld, different tapes kept %zu\n",N,fix,A.n,A.del,A.kinds[0],A.kinds[1],A.kinds[2],A.ptr,A.kinds[3],A.keys.size());}
