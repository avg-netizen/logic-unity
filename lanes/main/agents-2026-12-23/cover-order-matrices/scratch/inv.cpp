// inv.cpp N L : all standard matrices with N rows and at most L columns (functions as in patterns-matrices/scratch/pm.cpp). Tests of candidate lemmas for
// "A covered by B, both standard => A <= B" by finite combinatorics.
//  L1: A covered by B, P the longest common beginning: then there is a covering that is the identity on P.
//  L2: p < q columns of B: the column q restricted to the columns before p (number of ancestors before p, row by row) is lexicographically <= column p.
//  L3: coverings of A by B are closed under pointwise minimum.
//  L4: A covered by B: the pointwise least covering found from the left is the identity on P.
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
  function<void(Mat)> gen=[&](Mat A){ if(!A.empty()){ if(!standard(A)) return; St.push_back(A);} if((int)A.size()<L) for(auto&c:cols[A.size()]){ Mat B=A; B.push_back(c); gen(B);} };
  gen({}); sort(St.begin(),St.end()); for(auto&A:St) R.push_back(rel(A)); printf("rows %d, columns <= %d, standard %zu\n",N,L,St.size());
  T l1{"L1 identity on the common beginning"},l2{"L2 later columns restricted are not larger"},l3{"L3 closed under minimum"},l4{"L4 leftmost covering is the identity on P"};
  for(size_t b=0;b<St.size();b++){ const Mat&B=St[b]; int n=B.size(); for(int p=0;p<n;p++) for(int q=p+1;q<n;q++){ Col c(N); for(int m=0;m<N;m++) c[m]=__builtin_popcount(R[b].r[m][q]&((1u<<p)-1)); l2(c<=B[p],n,[&]{return s(B)+" p="+to_string(p)+" q="+to_string(q);}); } }
  l2.out(); fflush(stdout);
  for(size_t a=0;a<St.size();a++) for(size_t b=a+1;b<St.size();b++) if(cov(R[a],R[b],0)){ const Mat&A=St[a],&B=St[b]; int p=0; while(p<(int)A.size()&&A[p]==B[p]) p++; auto nm=[&]{return s(A)+" in "+s(B);}; size_t z=100*B.size()+A.size();
    l1(cov(R[a],R[b],p),z,nm); if(B.size()<=5+(N==1)){ vector<int> h(A.size()); vector<vector<int>> H; covs(R[a],R[b],0,h,0,[&](const vector<int>&k){H.push_back(k);return false;}); set<vector<int>> S(H.begin(),H.end()); bool ok=true; for(auto&x:H) for(auto&y:H){ vector<int> w(x.size()); for(size_t i=0;i<w.size();i++) w[i]=min(x[i],y[i]); if(!S.count(w)) ok=false; } l3(ok,z,nm); bool id=true; for(int i=0;i<p;i++) id&=H[0][i]==i; l4(id,z,nm);} }
  l1.out(); l3.out(); l4.out(); }
