// exact3.cpp N K : as exact.py (NOTE 6.1), fast: all patterns of order N <= 3 with at most K points, all steps R and T+, all Y; are the laws satisfied without closing?
// K = 6 is complete for all sizes. Also tested on each step, for N = 3: the invariants of NOTE section 8 (triple, gap) pass from the old pattern to the new one.
#include <bits/stdc++.h>
using namespace std; typedef vector<vector<unsigned char>> S;
bool step(S&s,int a,int c,int d,vector<int>&Y){ int n=s.size(),q=Y.size(),k=s[a][c],h=d>a?s[a][d]:0; if(!k||(d>a&&h<2)||!q) return false; int top=d==a?k-1:min(k-1,h-2); auto f=[&](int x){return x<d?x:x+q;}; S t(n+q,vector<unsigned char>(n+q,0));
  for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) t[f(i)][f(j)]=s[i][j];
  for(int i=0;i<q;i++){ int y=Y[i]; for(int j=i+1;j<q;j++) t[d+i][d+j]=s[y][Y[j]]; for(int z=0;z<a;z++) t[z][d+i]=s[z][y]; if(d>a){ int r=min(h-1,y==a?3:(int)s[a][y]); for(int z=a;z<d;z++) t[z][d+i]=min(r,(int)s[z][d]); } int r=min(top,(int)s[y][c]); for(int w=d;w<n;w++) t[d+i][f(w)]=min(r,w==d?3:(int)s[d][w]); }
  s.swap(t); return true; }
bool laws(const S&s){ int n=s.size(); for(int x=0;x<n;x++) for(int y=x+1;y<n;y++) for(int z=y+1;z<n;z++){ if(s[x][z]<min(s[x][y],s[y][z])) return false; if(s[x][y]<min((int)s[x][z],s[y][z]+1)) return false; } return true; }
int N,K; long pat_=0,st_=0,bad=0,it=0,ig=0;
bool target(const S&s,int c){ for(int u=0;u<c;u++) if(s[u][c]>=3) return true; return false; }
bool triple(const S&s){ int n=s.size(); if(target(s,n-1)) return true; for(int v=0;v<n-1;v++) if(target(s,v)) for(int w=v+1;w<n-1;w++) if(s[v][w]>=2) return true; return false; } // the hypothesis fails
bool gap(const S&s){ int n=s.size(); for(int a=0;a<n;a++) for(int c=a+1;c<n;c++) if(s[a][c]>=3) for(int q=a+1;q<c;q++) if(s[q][c]>=2) return true; return false; }
void rec(S s){ int n=s.size(); pat_++; bool t0=!triple(s),g0=t0&&!gap(s);
  for(int a=0;a<n;a++) for(int c=a+1;c<n;c++) if(s[a][c]) for(int d=a;d<n;d++){ if(d>a&&s[a][d]<2) continue; for(int b=1;b<(1<<(c-a));b++){ vector<int> Y; for(int t=0;t<c-a;t++) if(b>>t&1) Y.push_back(a+t); S r=s; if(!step(r,a,c,d,Y)) continue; st_++; if(!laws(r)) bad++; if(t0&&triple(r)) it++; if(g0&&gap(r)) ig++; } }
  if(n==K) return; S r(n+1,vector<unsigned char>(n+1,0)); for(int i=0;i<n;i++) for(int j=0;j<n;j++) r[i][j]=s[i][j];
  function<void(int)> g=[&](int i){ if(i<0){ if(laws(r)) rec(r); return; } for(int m=0;m<=N;m++){ r[i][n]=m; bool ok=true; for(int z=i+1;z<n&&ok;z++) ok=r[i][n]>=min(r[i][z],r[z][n])&&r[i][z]>=min((int)r[i][n],r[z][n]+1); if(ok) g(i-1); } r[i][n]=0; }; g(n-1); }
int main(int ac,char**av){ N=atoi(av[1]);K=atoi(av[2]); rec(S(1,vector<unsigned char>(1,0))); printf("N %d K %d: patterns %ld, steps %ld, not exact %ld; triple invariant lost %ld, gap invariant lost %ld\n",N,K,pat_,st_,bad,it,ig); }
