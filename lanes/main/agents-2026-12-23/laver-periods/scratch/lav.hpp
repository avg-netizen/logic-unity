#include <cstdio>
#include <cstdlib>
#include <vector>
using namespace std;
// table of S_n; entries stored as n - value
struct Table { int n; vector<int> e; vector<int> pos,len;
 Table(int N):n(N),pos(N+1),len(N+1){ e.reserve(20ll*N);
  for(int a=1;a<N;++a){ int x=a-1,s=e.size(),arg=N-a;
   while(true){ e.push_back(x); if(!x)break; x=e[pos[x]+arg%len[x]]; }
   pos[a]=s; len[a]=e.size()-s; } }
 int per(int r)const{return r==n?n:len[n-r];}
 int T(int r,int c)const{ if(r==n)return (c-1)%n+1; return n-e[pos[n-r]+(c-1)%len[n-r]]; }
};
