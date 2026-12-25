// pm.cpp N L : matrices with N rows and at most L columns (BM4, definition of Hunter, arXiv 2307.04606v3, Def. 1.1) against pure patterns of order N.
// column i = point i; i <=_{m+1} j iff i = j or column i is an m-ancestor of column j.
#include <bits/stdc++.h>
using namespace std;
typedef vector<int> Col; typedef vector<Col> Mat; int N,L;
int parent(const Mat&A,int m,int i,vector<vector<int>>&P){ // m-parent, P[k] for k<m known
  for(int j=i-1;j>=0;j--) if(A[j][m]<A[i][m]){ if(m==0) return j; int a=P[m-1][i]; while(a>j) a=P[m-1][a]; if(a==j) return j; } return -1; }
vector<vector<int>> parents(const Mat&A){ vector<vector<int>> P(N,vector<int>(A.size(),-1)); for(int m=0;m<N;m++) for(size_t i=0;i<A.size();i++) P[m][i]=parent(A,m,i,P); return P; }
struct Rel{int n; vector<vector<vector<char>>> r;}; // r[m][i][j]: i = j or i m-ancestor of j
Rel rel(const Mat&A){ auto P=parents(A); int n=A.size(); Rel R{n,vector<vector<vector<char>>>(N,vector<vector<char>>(n,vector<char>(n,0)))}; for(int m=0;m<N;m++) for(int j=0;j<n;j++){ int a=j; while(a>=0){ R.r[m][a][j]=1; a=P[m][a]; } } return R; }
Mat expand(const Mat&A,int n){ if(A.empty()) return A; auto P=parents(A); int c=A.size()-1,m0=-1; for(int m=0;m<N;m++) if(P[m][c]>=0) m0=m; Mat B(A.begin(),A.end()-1); if(m0<0) return B; int r=P[m0][c]; Rel R=rel(A);
  for(int i=1;i<=n;i++) for(int d=r;d<c;d++){ Col D=A[d]; for(int m=0;m<m0;m++) if(R.r[m][r][d]) D[m]+=i*(A[c][m]-A[r][m]); B.push_back(D);} return B; }
Mat chain(int k){ Mat A; for(int i=0;i<=k;i++) A.push_back(Col(N,i)); return A; }
bool standard(const Mat&A){ // descend from the chain (0..0)(1..1)...(k..k), which is an expansion of (0^{N+1})(1^{N+1})
  if(A.empty()) return true; Mat S=chain(A.size()); if(S<A) return false; while(S!=A){ if(S<A) return false; int n=0; Mat T=expand(S,0); while(T<A){ if(T.size()>=A.size()) return false; /* all later expansions extend T, so stay below A */ n++; Mat U=expand(S,n); if(U==T) return false; T=U; } S=T; } return true; }
bool cov(const Rel&P,const Rel&Q){ if(P.n>Q.n) return false; vector<int> h(P.n); function<bool(int,int)> go=[&](int i,int from)->bool{ if(i==P.n) return true; for(int y=from;y<=Q.n-(P.n-i);y++){ bool ok=true; for(int a=0;a<i&&ok;a++) for(int m=0;m<N;m++) if(P.r[m][a][i]&&!Q.r[m][h[a]][y]){ok=false;break;} if(ok){ h[i]=y; if(go(i+1,y+1)) return true; } } return false; }; return go(0,0); }
bool pattern(const Rel&R){ for(int m=0;m<N;m++) for(int x=0;x<R.n;x++) for(int y=x;y<R.n;y++) for(int z=y;z<R.n;z++){ auto lo=[&](int a,int b){ return m==0? a<=b : (bool)R.r[m-1][a][b]; }; if(R.r[m][x][y]&&!lo(x,y)) return false; if(R.r[m][x][y]&&R.r[m][y][z]&&!R.r[m][x][z]) return false; if(lo(x,y)&&lo(y,z)&&R.r[m][x][z]&&!R.r[m][x][y]) return false; } return true; }
string s(const Mat&A){ string t; for(auto&c:A){ t+="("; for(int m=0;m<N;m++){ if(m) t+=","; t+=to_string(c[m]); } t+=")"; } return t.empty()?"()":t; }
int main_old(int ac,char**av){ N=atoi(av[1]); L=atoi(av[2]);
  // all arrays with entries <= column index, entries not increasing downwards; first column 0
  vector<Mat> St; long arr=0,badpat=0,nh=0; map<vector<vector<vector<char>>>,Mat> seen,seenAll; long twice=0; string nhx,tw;
  vector<Col> cols[12]; for(int i=0;i<=L;i++){ function<void(Col)> g=[&](Col c){ if((int)c.size()==N){ cols[i].push_back(c); return; } int hi=c.empty()?i:c.back(); for(int v=0;v<=hi;v++){ Col d=c; d.push_back(v); g(d);} }; g({}); }
  function<void(Mat)> gen=[&](Mat A){ if(!A.empty()){ arr++; Rel R=rel(A); if(!pattern(R)) badpat++; seenAll.emplace(R.r,A); 
      if(!standard(A)) { return; } St.push_back(A);
      bool ht=true; for(int j=0;j<R.n;j++) for(int m=0;m<N;m++){ int h=-1; for(int i=0;i<=j;i++) h+=R.r[m][i][j]; if(h!=A[j][m]) ht=false; } if(!ht){ nh++; if(nhx.empty()) nhx=s(A);} 
      auto q=seen.emplace(R.r,A); if(!q.second){ twice++; if(tw.empty()) tw=s(A)+" and "+s(q.first->second);} }
    if((int)A.size()<L) for(auto&c:cols[A.size()]){ Mat B=A; B.push_back(c); gen(B);} };
  gen({}); sort(St.begin(),St.end());
  printf("rows %d, columns <= %d: extended arrays %ld (prefix standard), not a pattern: %ld; standard %zu; entry differs from number of ancestors: %ld %s; same pattern twice: %ld %s\n",N,L,arr,badpat,St.size(),nh,nhx.c_str(),twice,tw.c_str());
  vector<Rel> R; for(auto&A:St) R.push_back(rel(A)); long c=0,up=0,nc=0; string e1; size_t best=99; long worst=0; string bx;
  for(size_t i=0;i<St.size();i++) for(size_t j=0;j<St.size();j++) if(i!=j){ bool k=cov(R[i],R[j]); if(k){ c++; if(i>j){ worst++; if(bx.empty()) bx=s(St[i])+" covered by smaller "+s(St[j]); } } else if(i<j){ nc++; size_t z=St[i].size()+St[j].size(); if(z<best){best=z; e1=s(St[i])+" < "+s(St[j]);} } }
  printf("  pairs covered: %ld, of these against the order: %ld %s; smaller but not covered: %ld, first %s\n",c,worst,bx.c_str(),nc,e1.c_str());
  // expansion under covering
  long ex=0,exc=0; best=99; string x; for(auto&A:St) for(int n=0;n<=3;n++){ Mat B=expand(A,n); if(B==A) continue; ex++; if(!cov(rel(B),rel(A))){ exc++; if(A.size()*10+n<best){best=A.size()*10+n; x=s(A)+"["+to_string(n)+"] = "+s(B);} } }
  printf("  expansions %ld, not covered by the matrix itself: %ld, first %s\n",ex,exc,x.c_str());
  // copy laws used by the reflection step: A[n+1] = G B0..Bn B(n+1): (prefix before Bn)+B(n+1) has the relations of A[n]; last column C behaves for rows < m0 as the first column of B(n+1)
  long cl=0,cb=0; for(auto&A:St){ auto P=parents(A); int cc=A.size()-1,m0=-1; for(int m=0;m<N;m++) if(P[m][cc]>=0) m0=m; if(m0<0) continue; int r=P[m0][cc],b=cc-r; Rel RA=rel(A); for(int n=0;n<=2;n++){ Rel X=rel(expand(A,n)),Y=rel(expand(A,n+1)); int q=r+n*b; cl++; bool ok=true;
      auto f=[&](int i){ return i<q? i : i+b; }; for(int m=0;m<N;m++){ for(int i=0;i<X.n;i++) for(int j=0;j<X.n;j++){ if(Y.r[m][i][j]!=X.r[m][i][j]) ok=false; if(Y.r[m][f(i)][f(j)]&&!X.r[m][i][j]) ok=false; }
        for(int i=0;i<b;i++) for(int j=0;j<b;j++) if(Y.r[m][q+i][q+b+j]){ if(!(m<m0&&RA.r[m][r+i][cc]&&RA.r[m][r][r+j])) ok=false; } } if(!ok) cb++; } }
  printf("  copy laws checked %ld, failures %ld\n",cl,cb);
}
Mat rd(const string&s){ Mat A; stringstream a(s); string c; while(getline(a,c,';')){ Col d; stringstream b(c); string e; while(getline(b,e,',')) d.push_back(stoi(e)); A.push_back(d);} return A; }
string wr(const Mat&A){ string t; for(size_t i=0;i<A.size();i++){ if(i) t+=";"; for(int m=0;m<N;m++){ if(m) t+=","; t+=to_string(A[i][m]);} } return t; }
int main(){ string l; long t=0,x=0,bad=0; while(getline(cin,l)){ size_t p=l.find("T "),q=l.find("X "); if(p==string::npos&&q==string::npos) continue; stringstream s(l.substr(p!=string::npos?p:q)); string k,a,b; int n; s>>k>>N>>a; Mat A=rd(a); if(k=="T"){ s>>b; Rel R=rel(A); string z; for(int m=0;m<N;m++) for(int i=0;i<R.n;i++) for(int j=0;j<R.n;j++) z+=R.r[m][i][j]?'1':'0'; t++; if(z!=b) bad++; } else { s>>n>>b; if(!s) b=""; x++; if(wr(expand(A,n))!=b){ bad++; } } } printf("relation tables %ld, expansions %ld, differences %ld\n",t,x,bad); }
