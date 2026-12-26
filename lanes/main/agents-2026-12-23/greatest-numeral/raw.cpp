// raw.cpp N: Laver table A_N; actions of the numerals on exponents. For every p < N, crit c, x(c) = b, x(b) = p, pins a_2 < ... < a_l inside (c, r), request r in (a_l, b):
// is the reply at r of the greatest matching numeral < 2^p the least reply of the class? Prints the failures (l = 2 and full pin sets).
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <map>
#include <array>
#include <string>
using namespace std; typedef unsigned u;
int N; vector<vector<u>> row; // row[x][y-1] = x*y for y up to the period; x in 1..2^N
u app(u x,u y){ auto&r=row[x]; return r[(y-1)%r.size()]; }
int main(int c_,char**v){ N=atoi(v[1]); u M=1u<<N; row.resize(M+1);
 row[M].resize(M); for(u y=1;y<=M;y++) row[M][y-1]=y;
 for(u x=M-1;x>=1;x--){ u z=x+1; for(;;){ row[x].push_back(z); if(z==M) break; z=app(z,x+1);} }
 auto val=[&](u z){int k=0; while(!(z&1)){z>>=1;k++;} return k;};
 size_t tot=0; for(auto&r:row) tot+=r.size(); printf("N=%d entries %zu\n",N,tot);
 long fail=0,classes=0;
 for(int p=2;p<N;p++){ // actions at level p+1: value of x*2^a modulo 2^(p+1)
  u P=1u<<p; vector<array<signed char,32>> A(P); 
  for(u x=1;x<P;x++) for(int a=0;a<=p;a++){ u z=app(x,1u<<a)&((P<<1)-1); A[x][a]= z?val(z):p+1; }
  auto crit=[&](u x){return val(x);} ;   // 2-adic valuation of x
  for(int full=0;full<2;full++) for(int r=1;r<p;r++) for(int a2=1;a2<r;a2++){ if(full&&a2!=1) continue;
   map<string,pair<u,pair<int,u>>> cl; // key -> (greatest, (least reply, by))
   for(u x=1;x<P;x++){ int c=crit(x); if(c>=(full?r-1:a2)) continue; int b=A[x][c]; if(b<=r||b>=p||A[x][b]!=p) continue;
     string k; k+=char(c); k+=char(b); if(full) for(int a=c+1;a<r;a++) k+=A[x][a]; else k+=A[x][a2];
     auto it=cl.find(k); int y=A[x][r]; if(it==cl.end()) cl[k]={x,{y,x}}; else { it->second.first=x; if(y<it->second.second.first) it->second.second={y,x}; } }
   for(auto&e:cl){ classes++; u g=e.second.first; if(A[g][r]>e.second.second.first){ fail++; if(fail<=60){ u y=e.second.second.second;
      printf("p=%d %s c=%d b=%d r=%d a2=%d greatest %u:",p,full?"full":"l=2",crit(g),A[g][crit(g)],r,a2,g); for(int a=0;a<=p;a++) printf(" %d",A[g][a]); printf(" | %u:",y); for(int a=0;a<=p;a++) printf(" %d",A[y][a]); puts(""); } } } }
  printf("p=%d classes %ld failures %ld\n",p,classes,fail); fflush(stdout); } }
