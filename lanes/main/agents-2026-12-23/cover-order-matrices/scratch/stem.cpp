// stem.cpp N L : the step o(B[n]) < o(B) with a stem S inside B|L (L = last column of B, r = bad root), W = B[n], n = 1, 2.
//  I:   r in S      => o_W(S | W after S) < o_B(S | B after S)      (all patterns B)
//  II:  S below r   => the same                                      (B with o(B) = d(B), "Max"; d = the term without maximum = the pattern itself)
//  III: r not in S, a point of S after r => the same                 (Max B)
//  Mx:  B Max => B[n] Max.   E1: B Max, K0 in B|L isomorphic to B|s, s < L, r not in K0, e in a copy => type of e over K0 <= B[s].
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
  T t1{"I   r in S, all B"},t2{"II  S below r, Max B"},t3{"III r not in S, S not below r, Max B"},t4{"Mx  Max B => Max B[n]"},t5{"E1  first copy point"}; long nm=0,ns=0;
  for(size_t b=0;b<St.size();b++){ const Mat&B=St[b]; int l=B.size()-1; auto P=parents(B); int m0=-1; for(int m=0;m<N;m++) if(P[m][l]>=0) m0=m; if(m0<0) continue; int r=P[m0][l]; bool mx=ismax(B,R[b]); if(mx){nm++; ns+=standard(B);}
    for(int n=1;n<=2;n++){ Mat W=expand(B,n); if(W.size()>14) continue; Rel QW=rel(W); int w=W.size(); if(mx) t4(ismax(W,QW),l,[&]{return s(B)+(standard(B)?" std":" not std")+" n="+to_string(n);});
      vector<vector<Tm>> ob(1u<<l),ow(1u<<l); auto aft=[&](unsigned S,int n){ unsigned h=S?(2u<<(31-__builtin_clz(S))):1u; return ((1u<<n)-1)&~(h-1); };
      Q=&R[b]; memo.clear(); for(unsigned S=0;S<(1u<<l);S++) ob[S]=o(S,aft(S,l+1)); Q=&QW; memo.clear(); for(unsigned S=0;S<(1u<<l);S++) ow[S]=o(S,aft(S,w));
      for(unsigned S=0;S<(1u<<l);S++){ bool ok=cl(ow[S],ob[S])<0; auto x=[&]{ string z=s(B)+" n="+to_string(n)+" S="; for(int q=0;q<l;q++) if(S>>q&1) z+=to_string(q)+" "; return z; }; if(S>>r&1) t1(ok,l,x); else if(mx&&S<(1u<<r)) t2(ok,l,x); else if(mx) t3(ok,l,x);
        if(mx&&S&&!(S>>r&1)){ Mat X=Sub(R[b],S); int k=X.size(); if(k<l&&equal(X.begin(),X.end(),B.begin())) for(int e=l;e<w;e++){ Col c(N); for(int m=0;m<N;m++) c[m]=__builtin_popcount(QW.r[m][e]&S); t5(c<=B[k],l,[&]{return x()+" e="+to_string(e);}); } } } } }
  printf("  Max patterns %ld, standard among them %ld\n",nm,ns); t1.out(); t2.out(); t3.out(); t4.out(); t5.out(); }
