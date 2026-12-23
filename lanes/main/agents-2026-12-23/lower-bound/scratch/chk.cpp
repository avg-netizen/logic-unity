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
struct Info{long c;string src;};
struct Work{unordered_map<string,Info>keys;long n=0,kinds[4]={0,0,0,0},ptr=0,del=0;};

static Row lim(int s,int n){return Row{0,1,2,s,n,n+1};}
static bool flat(const Pat&p){int n=p.size(); if(n<5)return false; if(p[2].s!=Row{0,1,2,3,4}||p[3].s!=lim(3,4)||p[3].l!=3||p[4].s!=Row{3,4,5,6})return false;
 for(int i=5;i<n;i++){int m=i+1; const R&r=p[i]; if(r.s==Row{3,4,m,m+1}&&r.l==1)continue; if(r.l==3&&r.s.size()==6&&r.s[0]==0&&r.s[1]==1&&r.s[2]==2&&r.s[3]>=5&&r.s[3]<m)continue; return false;} return true;}
int maxQ[40],ch[40];string wit[40];long bad=0,cnt=0,capd=0;
static vector<vector<R>> RS; static int one[40];
static void run(const Pat&C,const R&r){Pat p=C;p.push_back(r);int c=C.size(),best=0,k=0,st=0;Pat q;cnt++;
 while(true){ if(p.size()==2)break; if(flat(p)&&(int)p.size()>best){best=p.size();k=st; if(st==1)one[c]=max(one[c],best);} if(st>60||p.size()>300){capd++;break;} st++;
  if(!copied(p,q)){p.pop_back();continue;} const R&t=p.back(); if(pre(t.s)&&t.s.size()==6&&t.l==3)break; if(pre(t.s)&&t.s.size()==5){p.pop_back();continue;} completeM(q);p.swap(q);}
 if(best>maxQ[c]){maxQ[c]=best;ch[c]=k;Pat z=C;z.push_back(r);wit[c]=str(z);} }
static int NM;
static void go(Pat&C){int c=C.size(); for(auto&r:RS[c+1])run(C,r); if(c>=NM)return; int m=c+1; auto nx=[&](R r){C.push_back(r);go(C);C.pop_back();};
 if(m==3)nx({Row{0,1,2,3,4},2}); else if(m==4)nx({lim(3,4),3}); else if(m==5)nx({Row{3,4,5,6},1}); else {for(int s=5;s<m;s++)nx({lim(s,m),3}); nx({Row{3,4,m,m+1},1});}}
int main(int a,char**v){NM=atoi(v[1]);RS.resize(NM+3);for(int i=1;i<=NM+1;i++)RS[i]=rowsAt(i);Pat C{{Row{0,1,2},1},{Row{0,1,2,3},1}};go(C);
 for(int c=2;c<=NM;c++){int b=max(c+2,max(2*c-4,3*c-13));printf("C %d: max Q %d (bound %d) one call %d (bound %d) steps %d  %s\n",c,maxQ[c],b,one[c],max(c+1,2*c-4),ch[c],wit[c].c_str());}printf("tapes %ld capped %ld\n",cnt,capd);}
