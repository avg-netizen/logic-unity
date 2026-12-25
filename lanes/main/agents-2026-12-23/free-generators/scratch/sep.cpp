// Separation of terms in two variables by pairs of elements of the free LD algebra on ONE generator.
// Word problem via braids: a*b = a sh(b) s1 sh(a)^-1 (Dehornoy); elements of A1 = closure of the empty braid.
// a = b in A1 iff the images of x1 under the Artin action agree; we evaluate the images at random points
// of SL2(F_p), p = 2^61-1.  "Different" is therefore certain, "equal" is only probable (then: collision reported).
// A2 is evaluated in the same way with y = charge at strand 1: x_i -> u x_i u^-1, u a letter fixed by all.
// usage: sep MAXSIZE CANDSIZE LEFTMAX
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64; typedef __uint128_t u128;
const u64 P=(1ULL<<61)-1;
u64 mul(u64 a,u64 b){u128 t=(u128)a*b;u64 r=(u64)(t&P)+(u64)(t>>61);return r>=P?r-P:r;}
u64 add(u64 a,u64 b){u64 r=a+b;return r>=P?r-P:r;}
u64 neg(u64 a){return a?P-a:0;}
struct M{u64 a,b,c,d;bool operator==(const M&o)const{return a==o.a&&b==o.b&&c==o.c&&d==o.d;}
 bool operator<(const M&o)const{return tie(a,b,c,d)<tie(o.a,o.b,o.c,o.d);}};
M operator*(const M&x,const M&y){return{add(mul(x.a,y.a),mul(x.b,y.c)),add(mul(x.a,y.b),mul(x.b,y.d)),add(mul(x.c,y.a),mul(x.d,y.c)),add(mul(x.c,y.b),mul(x.d,y.d))};}
M inv(const M&x){return{x.d,neg(x.b),neg(x.c),x.a};}
const int N=4096; const int CH=1<<20;            // letters: +-i = sigma_i^{+-1}; +-(CH+i) = charge on strand i
typedef vector<int> W;
mt19937_64 rng(12345); M base[N+8]; M U; long maxs=0;
M rnd(){u64 a=rng()%P,b=rng()%P,c=rng()%P; M l{1,0,a,1},m{1,b,0,1},n{1,0,c,1};return l*m*n;}
void push(W&w,int x){if(!w.empty()&&w.back()==-x)w.pop_back();else w.push_back(x);}
W star(const W&a,const W&b){W r=a;for(int x:b)push(r,x>0?x+1:x-1);push(r,1);for(int i=a.size();i--;)push(r,a[i]>0?-(a[i]+1):-(a[i]-1));return r;}
vector<M> g(N+8);
M value(const W&w){int mx=1;for(int x:w){int k=abs(x)&(CH-1);mx=max(mx,k+1);}if(mx>N){fprintf(stderr,"strands\n");exit(1);}
 copy(base,base+mx+2,g.begin());
 for(int x:w){int k=abs(x);if(k>=CH){k-=CH;g[k]=x>0?U*g[k]*inv(U):inv(U)*g[k]*U;}
  else if(x>0){M t=g[k]*g[k+1]*inv(g[k]);g[k+1]=g[k];g[k]=t;}else{M t=inv(g[k+1])*g[k]*g[k+1];g[k]=g[k+1];g[k+1]=t;}}
 return g[1];}
struct T{int l,r;string s;}; vector<T> ts;
void gen(int mx,vector<string> gens){ts.clear();vector<vector<int>>by(mx+1);for(auto&x:gens){by[1].push_back(ts.size());ts.push_back({-1,-1,x});}
 for(int n=2;n<=mx;n++)for(int i=1;i<n;i++)for(int a:by[i])for(int b:by[n-i]){by[n].push_back(ts.size());
  string A=ts[a].l<0?ts[a].s:"("+ts[a].s+")",B=ts[b].l<0?ts[b].s:"("+ts[b].s+")";ts.push_back({a,b,A+B});}}
int main(int c,char**v){int mx=atoi(v[1]),cs=atoi(v[2]),lm=atoi(v[3]);for(auto&m:base)m=rnd();U=rnd();
 // candidates in A1
 vector<pair<string,W>> cand; map<M,int> seen; gen(cs,{"x"});vector<W> w(ts.size());
 for(size_t i=0;i<ts.size();i++){w[i]=ts[i].l<0?W():star(w[ts[i].l],w[ts[i].r]);M m=value(w[i]);if(!seen.count(m)){seen[m]=1;cand.push_back({ts[i].s,w[i]});}}
 {W l;for(int k=1;k<=lm;k++){if(k>1)l=star(l,W());M m=value(l);printf("left power %d braid length %zu\n",k,l.size());if(!seen.count(m)){seen[m]=1;cand.push_back({"L"+to_string(k),l});}}}
 printf("candidates %zu\n",cand.size());
 gen(mx,{"a","b"});int n=ts.size();vector<M> tr(n);w.assign(n,W());
 map<M,int> cls;vector<int> rep;
 for(int i=0;i<n;i++){w[i]=ts[i].l<0?(i?W{CH+1}:W()):star(w[ts[i].l],w[ts[i].r]);tr[i]=value(w[i]);if(!cls.count(tr[i])){cls[tr[i]]=i;rep.push_back(i);}}
 printf("terms %d classes in A2 %zu\n",n,rep.size());
 vector<tuple<int,string,string>> res;
 for(size_t i=0;i<cand.size();i++)for(size_t j=0;j<cand.size();j++)if(i!=j){
  map<M,int> s;int col=0;string ex;vector<W> e(n);size_t tot=0;bool big=false;
  for(int k:rep){ // compute words for needed subterms
   function<void(int)> f=[&](int q){if(!e[q].empty()||q<2){if(q<2)e[q]=q?cand[j].second:cand[i].second;return;}f(ts[q].l);f(ts[q].r);e[q]=star(e[ts[q].l],e[ts[q].r]);};
   f(k);tot+=e[k].size();if(tot>200000000){big=true;break;}M m=value(e[k]);auto it=s.find(m);
   if(it!=s.end()){col++;if(ex.empty()){ex=ts[it->second].s+" = "+ts[k].s;}}else s[m]=k;}
  if(big)ex="TOO BIG "+ex;
  res.push_back({big?1000000+col:col,cand[i].first+" , "+cand[j].first,ex});}
 sort(res.begin(),res.end());for(size_t i=0;i<res.size()&&i<60;i++)printf("%d  [%s]  %s\n",get<0>(res[i]),get<1>(res[i]).c_str(),get<2>(res[i]).c_str());
 printf("pairs without collision: %ld of %zu\n",count_if(res.begin(),res.end(),[](auto&r){return get<0>(r)==0;}),res.size());}
