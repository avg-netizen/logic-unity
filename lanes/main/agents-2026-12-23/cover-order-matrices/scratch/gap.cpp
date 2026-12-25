// gap.cpp L : N = 2, all patterns B with at most L points.  H(B,p0): every K containing [0,p0) has sub(K) <= B.
//  G: H(B,p0), C a position, r a row-0 ancestor of C, K inside [0,C), [0,p0) in K, r not in K, K isomorphic to B|s (s = |K|), K has a point after r,
//     no point of K after r is a row-0 ancestor of C, B[s][0] = number of row-0 ancestors of C in K   =>   impossible.   (p0 minimal with H.)
//  A: H(B,p0), u not in K, u >= p0, k the next point of K after u, u a row-1 ancestor of k, K isomorphic to B|s, j = place of k, the columns j..s of B no chain => impossible.
//  X: H(B,p0), p0 <= p < q, type of q over [0,p) = B[p], no row-1 ancestor of q in [p,q)  =>  H([0,p)+T(q), p).
//  Counted: "ok" = the hypotheses without H hold and H fails (or X true); "fail" = a counterexample.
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
  auto Sub=[&](const Rel&Q,unsigned K){ Mat M; for(int q=0;q<Q.n;q++) if(K>>q&1){ Col c(N); for(int m=0;m<N;m++) c[m]=__builtin_popcount(Q.r[m][q]&K); M.push_back(c);} return M; };
  auto minp=[&](const Mat&B,const Rel&Q){ int n=Q.n,p=0; for(unsigned K=0;K<(1u<<n);K++){ int t=__builtin_ctz(~K); if(t+1>p&&Sub(Q,K)>B) p=t+1; } return p; };
  T g{"G"},A{"A"},x{"X"}; map<Mat,int> mp;
  for(size_t b=0;b<St.size();b++) mp[St[b]]=minp(St[b],R[b]);
  for(size_t b=0;b<St.size();b++){ const Mat&B=St[b]; const Rel&Q=R[b]; int n=B.size(),p0=mp[B];
    for(unsigned K=0;K<(1u<<n);K++){ int s1=__builtin_popcount(K); if(s1>=n) continue; Mat X=Sub(Q,K); if(!equal(X.begin(),X.end(),B.begin())) continue; bool pre=((1u<<p0)-1&~K)==0;
      auto e=[&]{return s(B)+" K="+s(X)+" mask "+to_string(K)+" p0="+to_string(p0);};
      for(int C=0;C<n;C++) if(!(K>>C)) for(int r=0;r<C;r++) if(!(K>>r&1)&&(Q.r[0][C]>>r&1)&&(K>>r)&&!((K&Q.r[0][C])>>r)&&__builtin_popcount(K&Q.r[0][C])==B[s1][0]) g(!pre,n,e);
      for(int u=0;u<n;u++) if(!(K>>u&1)&&(K>>u)){ int k=u; while(!(K>>k&1)) k++; if(!(Q.r[1][k]>>u&1)) continue; int j=__builtin_popcount(K&((1u<<k)-1)); bool ch=true; for(int m=j;m<s1;m++) if(B[m+1][0]!=B[m][0]+1||B[m+1][1]!=B[m][1]+1) ch=false; if(!ch) A(!pre||u<p0,n,e); } }
    for(int p=p0;p<n;p++) for(int q=p+1;q<n;q++){ unsigned l=(1u<<p)-1; if(__builtin_popcount(Q.r[0][q]&l)!=B[p][0]||__builtin_popcount(Q.r[1][q]&l)!=B[p][1]||(Q.r[1][q]>>p)) continue; unsigned t=l|1u<<q; for(int y=q+1;y<n;y++) if(Q.r[0][y]>>q&1) t|=1u<<y; Mat X=Sub(Q,t); x(mp[X]<=p,n,[&]{return s(B)+" p="+to_string(p)+" q="+to_string(q);}); } }
  g.out(); A.out(); x.out(); }
