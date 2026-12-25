// max.cpp N L : all patterns of order N with at most L points, as matrices whose entries are the numbers of ancestors.
//  Std: standard.  Max: every pattern covered by B is lexicographically <= B (tested with the sub-patterns of B only: a covered pattern has
//  a sub-pattern of B with at least its relations, which is not smaller).  Del: B without the columns p..q-1 is <= B, for all p < q.
//  Loc: the same for the deletion, but only the first column is compared (L2 of inv.cpp).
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
  long c[16]={0}; string x[16]; size_t z[16]; fill(z,z+16,999);
  for(size_t b=0;b<St.size();b++){ const Mat&B=St[b]; int n=B.size(); auto sub=[&](unsigned K){ vector<int> k; for(int i=0;i<n;i++) if(K>>i&1) k.push_back(i); Mat M; for(int q:k){ Col c(N); for(int m=0;m<N;m++) c[m]=__builtin_popcount(R[b].r[m][q]&K); M.push_back(c);} return M; };
    bool st=standard(B),mx=true,dl=true,lc=true; for(unsigned K=1;K<(1u<<n)&&mx;K++) mx=sub(K)<=B; unsigned F=(1u<<n)-1; for(int p=0;p<n;p++) for(int q=p+1;q<n;q++){ Mat M=sub(F&~((1u<<q)-(1u<<p))); dl&=M<=B; lc&=M[p]<=B[p]; }
    int k=st|mx<<1|dl<<2|lc<<3; c[k]++; if((size_t)n<z[k]){z[k]=n;x[k]=s(B);} }
  for(int k=0;k<16;k++) if(c[k]) printf("  Std %d Max %d Del %d Loc %d : %ld, first %s\n",k&1,k>>1&1,k>>2&1,k>>3,c[k],x[k].c_str()); }
