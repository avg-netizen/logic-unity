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
static Pat parse(const char*c){Pat p;R r;int x=-1;for(;*c;c++){if(*c=='('){r.s.clear();r.l=0;}else if(*c>='0'&&*c<='9'){x=0;while(*c>='0'&&*c<='9')x=x*10+*c++-'0';c--;r.s.push_back(x);}
  else if(*c==')'){int n=r.s.size();r.l=n%2?(n-1)/2:(n==4?1:n/2-1);p.push_back(r);if(c[1]=='/'){c+=2;p.back().l=atoi(c);while(c[1]>='0'&&c[1]<='9')c++;}}}return p;}
int main(int c,char**v){Pat p=parse(v[1]),q;long S=atol(v[2]);size_t mr=atol(v[3]);long sh=atol(v[4]);long nm=0,nd=0,ns=0;size_t big=0,low=1e9;
  for(long i=0;i<=S;i++){big=max(big,p.size());
    if(i<sh){printf("%ld [%zu] %s\n",i,p.size(),str(p).c_str());}
    if(p.size()==2){printf("ZERO after %ld steps: M %ld del %ld succ %ld max rows %zu rank %ld\n",i,nm,nd,ns,big,ns);return 0;}
    if(p.size()>mr){printf("CAP rows %zu at step %ld succ %ld\n",p.size(),i,ns);return 0;}
    if(!copied(p,q)){p.pop_back();nd++;continue;}const R&t=p.back();
    if(pre(t.s)&&t.s.size()==6&&t.l==3){printf("LIMIT at step %ld rows %zu succ %ld max %zu %s\n",i,p.size(),ns,big,p.size()<60?str(p).c_str():"");return 0;}
    if(pre(t.s)&&t.s.size()==5){ns++;p.pop_back();continue;}
    completeM(q);p.swap(q);nm++;}
  printf("CAP steps, rows %zu max %zu M %ld del %ld succ %ld\n",p.size(),big,nm,nd,ns);}
