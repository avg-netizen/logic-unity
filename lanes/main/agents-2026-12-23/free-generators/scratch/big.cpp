// Separation of terms in two variables by pairs of elements of the free LD algebra on ONE generator.
// Word problem via braids: a*b = a sh(b) s1 sh(a)^-1 (Dehornoy); elements of A1 = closure of the empty braid.
// a = b in A1 iff the images of x1 under the Artin action agree; we evaluate the images at random points
// of SL2(F_p), p = 2^61-1.  "Different" is therefore certain, "equal" is only probable (then: collision reported).
// A2 is evaluated in the same way with y = charge at strand 1: x_i -> u x_i u^-1, u a letter fixed by all.
// usage: big MAXSIZE A B [A B ...]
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
// large sizes: terms of size > CACHE are evaluated by recursion on the action, only hashes are kept
struct Nd{int l,r;}; 
vector<vector<Nd>> by; // by[size] : children encoded as (size*2^40...) kept separately
vector<vector<array<int,4>>> trm; // size-> list of {sl,il,sr,ir}
int CACHE;
struct Ctx{vector<vector<W>> cw;} ;
void act(const W&w,int o,bool inverse){
 if(!inverse)for(int x:w){int k=abs(x);if(k>=CH){k-=CH;k+=o;g[k]=x>0?U*g[k]*inv(U):inv(U)*g[k]*U;}else{k+=o;if(x>0){M t=g[k]*g[k+1]*inv(g[k]);g[k+1]=g[k];g[k]=t;}else{M t=inv(g[k+1])*g[k]*g[k+1];g[k]=g[k+1];g[k+1]=t;}}}
 else for(int z=w.size();z--;){int x=-w[z];int k=abs(x);if(k>=CH){k-=CH;k+=o;g[k]=x>0?U*g[k]*inv(U):inv(U)*g[k]*U;}else{k+=o;if(x>0){M t=g[k]*g[k+1]*inv(g[k]);g[k+1]=g[k];g[k]=t;}else{M t=inv(g[k+1])*g[k]*g[k+1];g[k]=g[k+1];g[k+1]=t;}}}}
void ev(const Ctx&c,int s,int i,int o,bool in){if(s<=CACHE){act(c.cw[s][i],o,in);return;}auto&t=trm[s][i];
 if(!in){ev(c,t[0],t[1],o,0);ev(c,t[2],t[3],o+1,0);act(W{1},o,0);ev(c,t[0],t[1],o+1,1);}
 else{ev(c,t[0],t[1],o+1,0);act(W{1},o,1);ev(c,t[2],t[3],o+1,1);ev(c,t[0],t[1],o,1);}}
Ctx mk(W A,W B){Ctx c;c.cw.resize(CACHE+1);c.cw[1]={A,B};for(int s=2;s<=CACHE;s++)for(auto&t:trm[s])c.cw[s].push_back(star(c.cw[t[0]][t[1]],c.cw[t[2]][t[3]]));return c;}
string str(int s,int i){if(s==1)return i?"b":"a";auto&t=trm[s][i];string A=str(t[0],t[1]),B=str(t[2],t[3]);if(t[0]>1)A="("+A+")";if(t[2]>1)B="("+B+")";return A+B;}
int main(int c,char**v){int mx=atoi(v[1]);CACHE=min(mx,6);for(auto&m:base)m=rnd();U=rnd();
 trm.resize(mx+1);trm[1]={{0,0,0,0},{0,1,0,0}};
 // only one representative per A2 class is kept, so products of representatives suffice
 set<pair<u64,u64>> A2;long cnt=0;
 auto val=[&](const Ctx&x,int s,int i){copy(base,base+110,g.begin());ev(x,s,i,0,0);return make_pair(g[1].a,g[1].b);};
 // build representatives size by size
 Ctx f;f.cw.resize(CACHE+1);f.cw[1]={W(),W{CH+1}};for(int i=0;i<2;i++)A2.insert(val(f,1,i));
 for(int s=2;s<=mx;s++){for(int a=1;a<s;a++)for(size_t i=0;i<trm[a].size();i++)for(size_t j=0;j<trm[s-a].size();j++){
   trm[s].push_back({a,(int)i,s-a,(int)j});int id=trm[s].size()-1;if(s<=CACHE)f.cw[s].push_back(star(f.cw[a][i],f.cw[s-a][j]));
   if(!A2.insert(val(f,s,id)).second){trm[s].pop_back();if(s<=CACHE)f.cw[s].pop_back();}}
  printf("size %d classes %zu\n",s,trm[s].size());fflush(stdout);}
 A2.clear();
 for(int z=2;z+1<c;z+=2){q=v[z];W A=pe();q=v[z+1];W B=pe();Ctx x=mk(A,B);vector<array<u64,3>> h;
  for(int s=1;s<=mx;s++)for(size_t i=0;i<trm[s].size();i++){auto p=val(x,s,i);h.push_back({p.first,p.second,((u64)s<<40)|i});}
  sort(h.begin(),h.end());vector<long> col(mx+1,0);map<u64,string> ex;
  for(size_t i=1;i<h.size();i++)if(h[i][0]==h[i-1][0]&&h[i][1]==h[i-1][1]){u64 a=h[i-1][2],b=h[i][2];int s=b>>40;col[s]++;if(ex.size()<400||b<ex.rbegin()->first){ex[b]=str(a>>40,a&((1ULL<<40)-1))+" = "+str(s,b&((1ULL<<40)-1));if(ex.size()>400)ex.erase(prev(ex.end()));}}
  printf("[%s , %s] collisions by size:",v[z],v[z+1]);for(int i=1;i<=mx;i++)printf(" %ld",col[i]);int k=0;for(auto&e:ex)if(k++<6)printf(" ; %s",e.second.c_str());puts("");fflush(stdout);}}
