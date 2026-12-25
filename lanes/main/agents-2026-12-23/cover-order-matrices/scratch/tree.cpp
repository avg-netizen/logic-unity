// tree.cpp N L : for a pattern B, p < q, S inside [0,p):  term_S(y) = D[type of y over S](o(S+y | points after y)).
//  H0: S = [0,p) (all p):  term_S(q) <= term_S(p).     H: the same for all S inside [0,p).
//  Here q runs only through the row-0 descendants of p, and points after y are taken in the row-0 tree of p ("H1").
//  Classes Std, Max, H0, H are compared on all patterns; then H(B) => H(B[n]) and Max(B) => Max(B[n]), n = 1, 2.
#include <bits/stdc++.h>
using namespace std;
typedef vector<int> Col; typedef vector<Col> Mat; int N,L;
int parent(const Mat&A,int m,int i,vector<vector<int>>&P){ for(int j=i-1;j>=0;j--) if(A[j][m]<A[i][m]){ if(m==0) return j; int a=P[m-1][i]; while(a>j) a=P[m-1][a]; if(a==j) return j; } return -1; }
vector<vector<int>> parents(const Mat&A){ vector<vector<int>> P(N,vector<int>(A.size(),-1)); for(int m=0;m<N;m++) for(size_t i=0;i<A.size();i++) P[m][i]=parent(A,m,i,P); return P; }
struct Rel{int n; vector<vector<unsigned>> r;}; // r[m][j]: bit set of the m-ancestors of j
Rel rel(const Mat&A){ auto P=parents(A); int n=A.size(); Rel R{n,vector<vector<unsigned>>(N,vector<unsigned>(n,0))}; for(int m=0;m<N;m++) for(int j=0;j<n;j++) for(int a=P[m][j];a>=0;a=P[m][a]) R.r[m][j]|=1u<<a; return R; }
Mat expand(const Mat&A,int n){ if(A.empty()) return A; auto P=parents(A); int c=A.size()-1,m0=-1; for(int m=0;m<N;m++) if(P[m][c]>=0) m0=m; Mat B(A.begin(),A.end()-1); if(m0<0) return B; int r=P[m0][c]; Rel R=rel(A);
  for(int i=1;i<=n;i++) for(int d=r;d<c;d++){ Col D=A[d]; for(int m=0;m<m0;m++) if(d==r||(R.r[m][d]>>r&1)) D[m]+=i*(A[c][m]-A[r][m]); B.push_back(D);} return B; }
Mat chain(int k){ Mat A; for(int i=0;i<=k;i++) A.push_back(Col(N,i)); return A; }
bool standard(const Mat&A){ if(A.empty()) return true; Mat S=chain(A.size()); if(S<A) return false; while(S!=A){ if(S<A) return false; int n=0; Mat T=expand(S,0); while(T<A){ if(T.size()>=A.size()) return false; n++; Mat U=expand(S,n); if(U==T) return false; T=U; } S=T; } return true; }
// all coverings, with the first fix columns fixed; calls f(h); stops if f returns true
bool covs(const Rel&P,const Rel&Q,int fix,vector<int>&h,int i,const function<bool(const vector<int>&)>&f){ if(i==P.n) return f(h); int from=i?h[i-1]+1:0,to=Q.n-(P.n-i); if(i<fix) from=to=i;
  for(int y=from;y<=to;y++){ bool ok=true; for(int m=0;m<N&&ok;m++) for(unsigned b=P.r[m][i];b;b&=b-1) if(!(Q.r[m][y]>>h[__builtin_ctz(b)]&1)){ok=false;break;} if(ok){ h[i]=y; if(covs(P,Q,fix,h,i+1,f)) return true; } } return false; }
bool cov(const Rel&P,const Rel&Q,int fix){ if(P.n>Q.n) return false; vector<int> h(P.n); return covs(P,Q,fix,h,0,[](const vector<int>&){return true;}); }
string s(const Mat&A){ string t; for(auto&c:A){ t+="("; for(int m=0;m<N;m++){ if(m) t+=","; t+=to_string(c[m]); } t+=")"; } return t.empty()?"()":t; }
struct T{ const char*n; long ok=0,bad=0; size_t z=999; string x; void operator()(bool b,size_t s,function<string()> f){ if(b) ok++; else { bad++; if(s<z){z=s;x=f();} } } void out(){ printf("  %s: %ld ok, %ld fail %s\n",n,ok,bad,x.c_str()); } };
vector<Mat> St; vector<Rel> R;
int main(int ac,char**av){ N=atoi(av[1]); L=atoi(av[2]);
  vector<Col> cols[14]; for(int i=0;i<=L;i++){ function<void(Col)> g=[&](Col c){ if((int)c.size()==N){ cols[i].push_back(c); return; } int hi=c.empty()?i:c.back(); for(int v=0;v<=hi;v++){ Col d=c; d.push_back(v); g(d);} }; g({}); }
  function<void(Mat)> gen=[&](Mat A){ if(!A.empty()){ Rel Q=rel(A); for(int m=0;m<N;m++) if(__builtin_popcount(Q.r[m].back())!=A.back()[m]) return; St.push_back(A);} if((int)A.size()<L) for(auto&c:cols[A.size()]){ Mat B=A; B.push_back(c); gen(B);} };
  gen({}); sort(St.begin(),St.end()); for(auto&A:St) R.push_back(rel(A)); printf("rows %d, columns <= %d, standard %zu\n",N,L,St.size());
  struct Tm{ Col t; vector<Tm> a; }; function<int(const vector<Tm>&,const vector<Tm>&)> cl; auto c1=[&](const Tm&x,const Tm&y){ if(x.t!=y.t) return x.t<y.t?-1:1; return cl(x.a,y.a); };
  cl=[&](const vector<Tm>&x,const vector<Tm>&y){ for(size_t i=0;i<x.size()&&i<y.size();i++){ int c=c1(x[i],y[i]); if(c) return c; } return x.size()==y.size()?0:x.size()<y.size()?-1:1; };
  const Rel*Q; map<pair<unsigned,unsigned>,vector<Tm>> memo; function<vector<Tm>(unsigned,unsigned)> o=[&](unsigned S,unsigned F)->vector<Tm>{ if(!F) return {}; auto k=make_pair(S,F); auto it=memo.find(k); if(it!=memo.end()) return it->second; vector<Tm> res; unsigned G=F; while(G){ int r=__builtin_ctz(G); unsigned U=0; for(unsigned b=G;b;b&=b-1){ int q=__builtin_ctz(b); if(q==r||(Q->r[0][q]>>r&1)) U|=1u<<q; }
      Tm best; bool h=false; for(unsigned b=U;b;b&=b-1){ int y=__builtin_ctz(b); Col t(N); for(int m=0;m<N;m++) t[m]=__builtin_popcount(Q->r[m][y]&S); if(h&&t<best.t) continue; Tm z{t,o(S|1u<<y,U&~((2u<<y)-1))}; if(!h||c1(z,best)>0){best=z;h=true;} }
      while(!res.empty()&&c1(res.back(),best)<0) res.pop_back(); res.push_back(best); G&=~U; } memo[k]=res; return res; };
  auto val=[&](const Rel&R0){ Q=&R0; memo.clear(); return o(0,(1u<<R0.n)-1); };
  auto Sub=[&](const Rel&Q,unsigned K){ Mat M; for(int q=0;q<Q.n;q++) if(K>>q&1){ Col c(N); for(int m=0;m<N;m++) c[m]=__builtin_popcount(Q.r[m][q]&K); M.push_back(c);} return M; };
  auto ismax=[&](const Mat&B,const Rel&Q){ for(unsigned K=1;K<(1u<<Q.n);K++) if(Sub(Q,K)>B) return false; return true; };
  auto her=[&](const Rel&R0,bool all){ Q=&R0; memo.clear(); int n=R0.n; unsigned full=(1u<<n)-1; auto term=[&](unsigned S,int y,unsigned tr){ Col t(N); for(int m=0;m<N;m++) t[m]=__builtin_popcount(R0.r[m][y]&S); return Tm{t,o(S|1u<<y,full&tr&~((2u<<y)-1))}; };
    for(int p=0;p<n;p++){ unsigned tr=1u<<p; for(int q=p+1;q<n;q++) if(R0.r[0][q]>>p&1) tr|=1u<<q; for(unsigned S=all?0:(1u<<p)-1;S<(1u<<p);S++){ Tm tp=term(S,p,tr); for(int q=p+1;q<n;q++) if(tr>>q&1) if(c1(term(S,q,tr),tp)>0) return false; } } return true; };
  map<string,pair<long,string>> cl4; T t1{"Max+H1 (B) => H1(B[n])"},t2{"Max(B) => Max(B[n])"};
  for(size_t b=0;b<St.size();b++){ const Mat&B=St[b]; bool sd=standard(B),mx=ismax(B,R[b]); if(!sd&&!mx){ if(R[b].n<=5&&her(R[b],false)) {auto&z=cl4["H0 but not Max"]; if(!z.first++) z.second=s(B);} auto&z=cl4["neither Std nor Max"]; if(!z.first++) z.second=s(B); continue; }
    bool h0=her(R[b],false),h=her(R[b],true); string k=string("Std ")+(sd?"1":"0")+" Max "+(mx?"1":"0")+" H0 "+(h0?"1":"0")+" H1 "+(h?"1":"0"); auto&z=cl4[k]; if(!z.first++) z.second=s(B);
    for(int n=1;n<=2;n++){ Mat W=expand(B,n); if(W.size()>11||W.empty()) continue; Rel QW=rel(W); auto x=[&]{return s(B)+(sd?" std":" not std")+" n="+to_string(n)+" -> "+s(W);}; if(mx) t2(ismax(W,QW),B.size(),x); if(h&&mx) t1(her(QW,true),B.size(),x); } }
  for(auto&q:cl4) printf("  %s: %ld  %s\n",q.first.c_str(),q.second.first,q.second.second.c_str()); t1.out(); t2.out(); }
