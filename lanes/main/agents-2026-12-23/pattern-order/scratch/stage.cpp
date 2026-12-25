// stage.cpp SIZE SEEDS : large stages of M(P) for N = 3 (exact steps R and T+, NOTE 6.1), and coverings of Q in them. For each of the four open pairs (P, A):
// is A covered strictly below the top of a stage of M(P)?  is P covered in a stage of M(A)?   (random steps; "found" is a proof, "not found" is only a test)
#include <bits/stdc++.h>
using namespace std; typedef vector<vector<unsigned char>> S; // S[i][j], i<j: greatest m with i <=_m j
mt19937 rg;
S mk(vector<array<int,3>> M){ int n=M.size(); S s(n,vector<unsigned char>(n,0)); for(int m=0;m<3;m++) for(int j=0;j<n;j++) for(int v=M[j][m],i=j-1;i>=0&&v>0;i--) if((m==0||s[i][j]>=m)&&M[i][m]==v-1){ s[i][j]=m+1; v--; } return s; }
bool step(S&s,int a,int c,int d,vector<int>&Y){ int n=s.size(),q=Y.size(),k=s[a][c],h=d>a?s[a][d]:0; if(!k||(d>a&&h<2)||!q) return false; int top=d==a?k-1:min(k-1,h-2); auto f=[&](int x){return x<d?x:x+q;}; S t(n+q,vector<unsigned char>(n+q,0));
  for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) t[f(i)][f(j)]=s[i][j];
  for(int i=0;i<q;i++){ int y=Y[i]; for(int j=i+1;j<q;j++) t[d+i][d+j]=s[y][Y[j]]; for(int z=0;z<a;z++) t[z][d+i]=s[z][y]; if(d>a){ int r=min(h-1,y==a?3:(int)s[a][y]); for(int z=a;z<d;z++) t[z][d+i]=min(r,(int)s[z][d]); } int r=min(top,(int)s[y][c]); for(int w=d;w<n;w++) t[d+i][f(w)]=min(r,w==d?3:(int)s[d][w]); }
  s.swap(t); return true; }
bool laws(const S&s){ int n=s.size(); for(int x=0;x<n;x++) for(int y=x+1;y<n;y++) for(int z=y+1;z<n;z++){ if(s[x][z]<min(s[x][y],s[y][z])) return false; if(s[x][y]<min((int)s[x][z],s[y][z]+1)) return false; } return true; }
bool cov(const S&q,const S&s,int lim){ int n=q.size(); vector<int> v(n); function<bool(int,int)> g=[&](int j,int lo){ if(j==n) return true; for(int x=lo;x<lim;x++){ bool ok=true; for(int i=0;i<j&&ok;i++) ok=s[v[i]][x]>=q[i][j]; if(!ok) continue; v[j]=x; if(g(j+1,x+1)) return true; } return false; }; return g(0,0); }
int main(int ac,char**av){ int sz=atoi(av[1]),sd=atoi(av[2]);
  vector<array<int,3>> P[4]={{{0,0,0},{1,1,0},{2,2,1},{3,1,1},{3,3,0}},{{0,0,0},{1,1,0},{2,2,1},{3,1,1},{3,2,0}},{{0,0,0},{1,1,0},{2,2,1},{3,1,1},{3,2,1}},{{0,0,0},{1,1,0},{2,1,1},{2,2,1},{3,0,0}}}, A[4]={{{0,0,0},{1,1,1},{2,2,0}},{{0,0,0},{1,1,1},{2,1,0}},{{0,0,0},{1,1,1},{2,1,1}},{{0,0,0},{1,1,1},{2,0,0}}};
  auto show=[&](const S&s){ for(size_t i=0;i<s.size();i++) for(size_t j=i+1;j<s.size();j++) if(s[i][j]) printf(" %zu<=%d %zu",i,s[i][j],j); puts(""); };
  for(int e=0;e<4;e++){ S p=mk(P[e]),q=mk(A[e]); printf("pair %d  P:",e+1); show(p); printf("        A:"); show(q); printf("  A covered in P: %d\n",cov(q,p,p.size()));
    int f1=0,f2=0,bad=0,m1=1e9,m2=1e9; for(int dir=0;dir<2;dir++) for(int r=0;r<sd;r++){ rg.seed(1000*r+dir); S s=dir?q:p; const S&g=dir?p:q; int tries=0; while((int)s.size()<sz&&tries++<100000){ int n=s.size(); int a=rg()%n,c=rg()%n,d=rg()%3?a:rg()%n; if(c<=a||d<a) continue; vector<int> Y; int full=rg()%2; for(int y=a;y<c;y++) if(full||rg()%2) Y.push_back(y); if((int)Y.size()>sz/3) continue; step(s,a,c,d,Y); }
        if(r<2&&!laws(s)) bad++; if(cov(g,s,dir?s.size():s.size()-1)){ if(dir){ f2++; m2=min(m2,(int)s.size()); } else { f1++; m1=min(m1,(int)s.size()); } } }
    printf("  stages of %d points, %d seeds: A strictly below the top of M(P): %d;  P in M(A): %d;  laws broken: %d\n",sz,sd,f1,f2,bad); fflush(stdout); } }
