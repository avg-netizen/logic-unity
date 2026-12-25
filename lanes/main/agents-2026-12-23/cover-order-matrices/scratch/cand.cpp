// cand.cpp N L : B any pattern of order N with at most L points and a bad root r (row m0), C = last column = L. W = B[1] = G B0 B1.
//  K a subset of W, K = K_G + K_0 + K_1 (parts in G, B0, B1), sub(K) = W|s + c, c > W[s]. Which subset of B is larger than B?
//  a: K_G K_0 C   b: K_G r K_0 C   c: K_G r K_1' C   d: K_G K_1' C  (K_1' = K_1 moved to B0).   Cases: s < L with r in K, s < L with r not in K, s >= L.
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
  auto sub=[&](const Rel&Q,unsigned K){ Mat M; for(int q=0;q<Q.n;q++) if(K>>q&1){ Col c(N); for(int m=0;m<N;m++) c[m]=__builtin_popcount(Q.r[m][q]&K); M.push_back(c);} return M; };
  const char*cs[3]={"s<L, r in K","s<L, r not in K","s>=L"}; map<string,long> ct[3]; map<string,pair<int,string>> ex[3];
  for(size_t b=0;b<St.size();b++){ const Mat&B=St[b]; int n=B.size(),l=n-1; auto P=parents(B); int m0=-1; for(int m=0;m<N;m++) if(P[m][l]>=0) m0=m; if(m0<0) continue; int r=P[m0][l]; Mat W=expand(B,1); if(W.size()>13) continue; Rel Q=rel(W); int w=W.size();
    for(unsigned K=1;K<(1u<<w);K++){ Mat X=sub(Q,K); size_t j=0; while(j<X.size()&&X[j]==W[j]) j++; if(j+1!=X.size()||X[j]<W[j]) continue; int s0=j; unsigned g=K&((1u<<r)-1),k0=K&((1u<<l)-1)&~((1u<<r)-1),k1=(K>>l)<<r,c=1u<<l,R0=1u<<r; if(!(K>>l)) continue; if(!k0) continue;
      int t=s0>=l?2:(K>>r&1)?0:1; string z; if(sub(R[b],g|k0|c)>B) z+="a"; if(sub(R[b],g|R0|k0|c)>B) z+="b"; if(sub(R[b],g|R0|k1|c)>B) z+="c"; if(sub(R[b],g|k1|c)>B) z+="d"; if(z.empty()) z="none"; ct[t][z]++; string e=s(B)+" W="+s(W)+" K="; for(int q=0;q<w;q++) if(K>>q&1) e+=to_string(q)+" "; e+="X="+s(X); if(!ex[t].count(z)||ex[t][z].first>n) ex[t][z]={n,e}; } }
  for(int t=0;t<3;t++){ printf("  case %s\n",cs[t]); for(auto&q:ct[t]) printf("    %s: %ld  %s\n",q.first.c_str(),q.second,ex[t][q.first].second.c_str()); } }
