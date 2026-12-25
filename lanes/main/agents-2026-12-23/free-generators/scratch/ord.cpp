// Separation of terms in two variables by pairs of elements of the free LD algebra on ONE generator.
// Word problem via braids: a*b = a sh(b) s1 sh(a)^-1 (Dehornoy); elements of A1 = closure of the empty braid.
// a = b in A1 iff the images of x1 under the Artin action agree; we evaluate the images at random points
// of SL2(F_p), p = 2^61-1.  "Different" is therefore certain, "equal" is only probable (then: collision reported).
// A2 is evaluated in the same way with y = charge at strand 1: x_i -> u x_i u^-1, u a letter fixed by all.
// usage: ord MAXSIZE A B [A B ...]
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
// Dehornoy order by handle reduction: sign of the main generator of the reduced word.
long steps;
int sgn(W w){ // returns +1,-1 (sigma-positive / negative), 0 trivial;  main = main index
 // greedy: repeatedly reduce the first (leftmost-ending) handle
 list<int> L(w.begin(),w.end()); // positions of last occurrences
 auto p=L.begin(); 
 // scan: keep vector of iterators for prefix
 vector<list<int>::iterator> st; 
 auto it=L.begin(); steps=0;
 while(it!=L.end()){
  int x=*it,k=abs(x);
  // find previous letter with index <=k
  auto j=it;bool h=false;
  while(j!=L.begin()){--j;int y=abs(*j);if(y<k)break;if(y==k){if(*j==-x)h=true;break;}}
  if(!h){++it;continue;}
  if(++steps>3000000)return 9;
  int e=*j>0?1:-1; // handle s_k^e ... s_k^-e ; inside only indices >k ; s_{k+1}^d -> s_{k+1}^-e s_k^d s_{k+1}^e
  auto z=next(j);
  while(z!=it){if(abs(*z)==k+1){int d=*z>0?1:-1;L.insert(z,-e*(k+1));*z=d*k;auto nz=next(z);L.insert(nz,e*(k+1));z=nz;}else ++z;}
  auto back=j;bool beg=(j==L.begin());if(!beg)back=prev(j);
  L.erase(j);it=L.erase(it);
  it=beg?L.begin():next(back); // restart just after the prefix
 }
 if(L.empty())return 0;int m=1<<30,sg=0;for(int x:L)if(abs(x)<m){m=abs(x);sg=x>0?1:-1;}return sg*(m==1?1:2);}
int cmp(const W&a,const W&b){W r;for(int i=a.size();i--;)push(r,-a[i]);for(int x:b)push(r,x);return sgn(r);} // + : a<b
// clash in A2 for terms: decided by the order of left divisions is not computed; we use A2 = lexicographic: compare in A2 through
// charges: reduce with charge letters is not needed, clash is found by erasing: see below
int main(int c,char**v){int mx=atoi(v[1]);for(auto&m:base)m=rnd();U=rnd();
 gen(mx,{"a","b"});int n=ts.size();vector<W> w(n);map<M,int> cls;vector<int> rep;
 for(int i=0;i<n;i++){w[i]=ts[i].l<0?(i?W{CH+1}:W()):star(w[ts[i].l],w[ts[i].r]);M m=value(w[i]);if(!cls.count(m)){cls[m]=i;rep.push_back(i);}}
 // orders under several substitutions
 vector<vector<signed char>> S;
 for(int z=2;z+1<c;z+=2){q=v[z];W A=pe();q=v[z+1];W B=pe();vector<W> e(n);e[0]=A;e[1]=B;for(int k=2;k<n;k++)e[k]=star(e[ts[k].l],e[ts[k].r]);
  vector<signed char> r;map<int,long> h;for(size_t i=0;i<rep.size();i++)for(size_t j=0;j<i;j++){int t=cmp(e[rep[j]],e[rep[i]]);h[t]++;r.push_back(t);}
  printf("[%s , %s]",v[z],v[z+1]);for(auto&x:h)printf("  sign %d: %ld",x.first,x.second);puts("");fflush(stdout);S.push_back(r);
  if(n<=30){vector<int> o=rep;sort(o.begin(),o.end(),[&](int i,int j){return i!=j&&cmp(e[i],e[j])>0;});for(int k:o)printf("%s < ",ts[k].s.c_str());puts("");}}
 for(size_t s=1;s<S.size();s++){long d=0;string ex;size_t p=0;for(size_t i=0;i<rep.size();i++)for(size_t j=0;j<i;j++,p++)if(S[s][p]!=S[s-1][p]){d++;if(d<=8)ex+=" ; "+ts[rep[j]].s+" ? "+ts[rep[i]].s+" "+to_string(S[s-1][p])+"->"+to_string(S[s][p]);}
  printf("changes %zu -> %zu : %ld %s\n",s-1,s,d,ex.c_str());}}
