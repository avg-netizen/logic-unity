// reach.cpp N: in A_N, the elements f = u_i c (all c; one row of the table), their action on the critical points m < N,
// and the critical points n < N reached from the settled Care-points (3 at i = 0, 1, 2) by repeated use of such f.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <map>
#include <set>
using namespace std; typedef unsigned u;
int N; u S; vector<vector<u>> R;
u ap(u a,u b){ if(a==S) return b; auto&r=R[a]; return r[(b-1)%r.size()]; }
int v(u x){ return __builtin_ctz(x); }
int main(int c,char**g){ N=atoi(g[1]); S=1u<<N; R.resize(S+1); size_t tot=0;
  for(u a=S-1;a>=1;a--){ auto&r=R[a]; u x=a+1; r.push_back(x); while(x!=S){ x=ap(x,a+1); r.push_back(x);} r.shrink_to_fit(); tot+=r.size(); }
  vector<u> w{1}; for(int k=0;k<4;k++) w.push_back(ap(1,w.back()));
  printf("A_%d (entries stored %zu) u0..u3 = %u %u %u %u\n",N,tot,w[0],w[1],w[2],w[3]);
  for(int i=0;i<3;i++){ auto&r=R[w[i]]; printf(" i=%d: %zu elements u_i c\n",i,r.size());
    for(size_t k=0;k<r.size();k++){ printf("   c=%2zu f=%7u:",k+1,r[k]); for(int m=0;m<N;m++){ int n=v(ap(r[k],1u<<m)); if(n>=N) break; printf(" %d",n);} printf("\n"); }
    map<int,pair<int,int>> from; vector<int> q{3}; from[3]={-1,0};
    for(size_t a=0;a<q.size();a++) for(size_t k=0;k<r.size();k++){ int n=v(ap(r[k],1u<<q[a])); if(n<N&&!from.count(n)) from[n]={q[a],(int)k+1},q.push_back(n); }
    printf("   reached from 3:"); for(auto&p:from) printf(" %d(%d,c=%d)",p.first,p.second.first,p.second.second); printf("\n"); } }
