// Separation of terms in two variables by pairs of elements of the free LD algebra on ONE generator.
// Word problem via braids: a*b = a sh(b) s1 sh(a)^-1 (Dehornoy); elements of A1 = closure of the empty braid.
// a = b in A1 iff the images of x1 under the Artin action agree; we evaluate the images at random points
// of SL2(F_p), p = 2^61-1.  "Different" is therefore certain, "equal" is only probable (then: collision reported).
// A2 is evaluated in the same way with y = charge at strand 1: x_i -> u x_i u^-1, u a letter fixed by all.
// usage: fam MAXSIZE A B [A B ...]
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
W rp(int n){W r;for(int k=2;k<=n;k++)r=star(W(),r);return r;}
W lp(int n){W r;for(int k=2;k<=n;k++)r=star(r,W());return r;}
// expression parser for candidates: x, R<n> right power, L<n> left power, (e*e)
const char*q;W pe(){if(*q=='('){q++;W a=pe();q++;W b=pe();q++;return star(a,b);}char t=*q++;if(t=='x')return W();int n=strtol(q,(char**)&q,10);return t=='R'?rp(n):lp(n);}
int main(int c,char**v){int mx=atoi(v[1]);for(auto&m:base)m=rnd();U=rnd();
 gen(mx,{"a","b"});int n=ts.size();vector<W> w(n);map<M,int> cls;vector<int> rep;vector<int> sz(n);
 for(int i=0;i<n;i++){sz[i]=0;for(char ch:ts[i].s)sz[i]+=(ch=='a'||ch=='b');w[i]=ts[i].l<0?(i?W{CH+1}:W()):star(w[ts[i].l],w[ts[i].r]);M m=value(w[i]);if(!cls.count(m)){cls[m]=i;rep.push_back(i);}}
 printf("terms up to size %d: %d, classes in A2 %zu\n",mx,n,rep.size());
 for(int z=2;z+1<c+0+1&&z+1<=c-1;z+=2){q=v[z];W A=pe();q=v[z+1];W B=pe();
  vector<W> e(n);e[0]=A;e[1]=B;vector<char> has(n,0);has[0]=has[1]=1;map<M,int> s;vector<int> col(mx+1,0);string ex;
  function<void(int)> f=[&](int k){if(has[k])return;f(ts[k].l);f(ts[k].r);e[k]=star(e[ts[k].l],e[ts[k].r]);has[k]=1;};
  for(int k:rep){f(k);M m=value(e[k]);auto it=s.find(m);if(it!=s.end()){int zz=sz[k];col[zz]++;if(ex.size()<200)ex+=" ; "+ts[it->second].s+" = "+ts[k].s;}else s[m]=k;}
  printf("[%s , %s] collisions by size:",v[z],v[z+1]);for(int i=1;i<=mx;i++)printf(" %d",col[i]);printf("  %s\n",ex.c_str());fflush(stdout);}}
