// d.cpp seed seconds rmin rmax: random well-formed tapes X0; along random calls, look for two long rows (2l+1 entries, longer than every row of X0)
// with the same band bottom s[l] and different s[l-1] (statement (d) of zfc-one-tape). Prints the first few, and the largest number of different s[l-1].
#include <bits/stdc++.h>
using namespace std; typedef vector<int> V; struct R{V s;int l;}; typedef vector<R> T;
bool ap(const V&s,const V&t,int l,V&o){int n=t.size(); if(n<l+2||t[n-l-2]<=0)return false; int lim=t[n-l-1],a=t[n-l-2]; o.clear();
 for(int x:s){ if(x>lim)return false; if(x<t[0])o.push_back(x); else if(x<a){auto it=lower_bound(t.begin(),t.end(),x); if(it==t.end()||*it!=x)return false; o.push_back(t[it-t.begin()+l]);} else o.push_back(t[n-2]+x-a);} return true;}
bool copied(const T&p,T&q){int N=p.size(); if(N==2)return false; const V&t=p[N-1].s;int l=p[N-1].l,n=t.size(); if(n<l+2)return false; int a=t[n-l-2],b=t[n-l-1]-1; if(a<1)return false;
 q.assign(p.begin(),p.end()-1); V o; for(int i=a;i<=b;i++){ if(!ap(p[i-1].s,t,l,o))return false; q.push_back({o,p[i-1].l}); } return true;}
int kind(const T&p){ if(p.size()==2)return 0; const V&s=p.back().s; int l=p.back().l; bool z=s[0]==0&&s.size()>2&&s[1]==1&&s[2]==2; if(z&&s.size()==6&&l==3)return 1; if(z&&s.size()==5)return 2; return 3;}
void fullcomp(T&p,int i){ V s=p[i-1].s; int l=p[i-1].l; V xs{s[l]}; while(xs.back()>s[l-1]){const V&r=p[xs.back()-1].s; xs.push_back(r[r.size()-3]);} V t(xs.begin()+1,xs.end()-1); if(xs.size()<3)return; reverse(t.begin(),t.end()); int u=t.size();
 T q(p.begin(),p.begin()+i-1); for(int r=0;r<=u;r++){V w(s.begin(),s.begin()+l); int k=min(r+1,u); w.insert(w.end(),t.begin(),t.begin()+k); w.insert(w.end(),s.begin()+l,s.end()-1); for(int j=0;j<=r;j++)w.push_back(i+1+j); 
  int ll=r<u?l+r+1:l+u; q.push_back({w,ll}); }
 for(size_t k=i;k<p.size();k++){R w=p[k]; for(int&x:w.s)if(x>i)x+=u; q.push_back(w);} p.swap(q);}
bool call(T&p,int m){T q; int k=kind(p); if(k==0)return false; if(!copied(p,q)||k==2){p.pop_back();return true;}
 if(k==1){int a=p.back().s[3]; p.pop_back(); for(int i=0;i<m;i++){int n=p.size()+1; p.push_back({{a,n,n+1},1}); if(!copied(p,q))return false; p.swap(q); if(p.size()>600)return false;} return true;}
 p.swap(q); for(int i=p.size();i>=1;i--)if(p[i-1].s.size()>3&&p[i-1].s.size()%2==1){fullcomp(p,i); if(p.size()>600)return false;} return true;}
string show(const T&p){string o; for(auto&r:p){o+="(";for(size_t i=0;i<r.s.size();i++)o+=(i?",":"")+to_string(r.s[i]); o+=")/"+to_string(r.l)+" ";} return o;}

struct Res{int best,cnt,at;}; 
Res run(const T&X0,int m0,int steps,int cap){T p=X0; size_t w0=0; for(auto&r:p)w0=max(w0,r.s.size()); Res z{0,0,0}; for(int i=0;i<steps;i++){ if(!call(p,m0)||(int)p.size()>cap)break; map<int,set<int>> D; for(auto&r:p)if(r.s.size()>w0&&r.s.size()==(size_t)2*r.l+1)D[r.s[r.l]].insert(r.s[r.l-1]); int b=0,k=0; for(auto&d:D){if((int)d.second.size()>b){b=d.second.size();k=0;} if((int)d.second.size()==b)k++;} if(b>z.best||(b==z.best&&k>z.cnt)){z={b,k,i+1};} } return z;}
mt19937_64 g; int rnd(int k){return (int)(g()%k);}
R row(int i){int m=1+rnd(min(i,6)); V a(i); iota(a.begin(),a.end(),0); shuffle(a.begin(),a.end(),g); a.resize(m); if(rnd(3)==0){for(int x=0;x<=2;x++)a.push_back(x);} sort(a.begin(),a.end()); a.erase(unique(a.begin(),a.end()),a.end()); a.push_back(i);a.push_back(i+1); int z=a.size(); int l=z%2?(z-1)/2:z==4?1:z/2-rnd(2); return {a,l};}
int main(int c,char**v){ g.seed(atoi(v[1])); double S=atof(v[2]); int cap=atoi(v[3]),maxr=atoi(v[4]); auto t0=clock(); Res top{0,0,0};
 auto el=[&]{return (clock()-t0)/(double)CLOCKS_PER_SEC;}; 
 while(el()<S){ T X; Res b{0,0,0}; // find a start with 2
  while(el()<S){ T p{{{0,1,2},1},{{0,1,2,3},1}}; int k=6+rnd(5); while((int)p.size()<k)p.push_back(row(p.size()+1)); Res r=run(p,1+rnd(2),50,200); if(r.best>=2){X=p;b=r;break;} }
  int fail=0; while(el()<S&&fail<4000){ T Y=X; int q=rnd(4); if(q==0&&(int)Y.size()<maxr)Y.push_back(row(Y.size()+1)); else if(q==1&&Y.size()>5)Y.pop_back(); else {int i=2+rnd(Y.size()-2); Y[i]=row(i+1);} Res r{0,0,0}; for(int m=1;m<=3;m++){Res x=run(Y,m,120,cap); if(make_pair(x.best,x.cnt)>make_pair(r.best,r.cnt))r=x;}
   if(make_pair(r.best,min(r.cnt,9))>=make_pair(b.best,min(b.cnt,9))){ if(r.best>b.best)fail=0; else fail++; X=Y;b=r;} else fail++; }
  if(make_pair(b.best,b.cnt)>make_pair(top.best,top.cnt)){top=b; cout<<"tops "<<b.best<<" bottoms "<<b.cnt<<" at call "<<b.at<<": "<<show(X); for(int m=1;m<=5;m++){Res x=run(X,m,300,900); cout<<" m"<<m<<":"<<x.best;} cout<<endl;} } }
