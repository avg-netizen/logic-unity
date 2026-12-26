// ever.cpp N: all numerals x < 2^p, p < N, with x(c) = b, x(b) = p, c = crit x < r < b. Groups by (c, b, pins) over all heights p; prints the different replies on (c, b).
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <map>
#include <set>
using namespace std; typedef unsigned u; int N; vector<vector<u>> row;
u app(u x,u y){ auto&r=row[x]; return r[(y-1)&(r.size()-1)]; }
int val(u z){int k=0; while(!(z&1)){z>>=1;k++;} return k;}
int main(int c_,char**v){ N=atoi(v[1]); int gap=atoi(v[2]); u M=1u<<N; row.resize(M+1);
 row[M].resize(M); for(u y=1;y<=M;y++) row[M][y-1]=y;
 for(u x=M-1;x>=1;x--){ u z=x+1; for(;;){ row[x].push_back(z); if(z==M) break; z=app(z,x+1);} }
 map<pair<int,int>,map<vector<int>,vector<int>>> S; // (c,b) -> replies on c+1..b-1 -> heights (first, count)
 for(u x=1;x<M/2;x++){ int c=val(x); u z=app(x,1u<<c); if(z==M) continue; int b=val(z); if(b<c+gap) continue; u t=app(x,1u<<b); if(t==M) continue; int p=val(t); if(x>=(1u<<p)) continue;
   vector<int> r; for(int a=c+1;a<b;a++) r.push_back(val(app(x,1u<<a))); auto&h=S[{c,b}][r]; if(h.empty()) h={p,0,(int)x}; h[0]=min(h[0],p); h[1]++; }
 for(auto&e:S){ printf("c=%d b=%d: %zu replies\n",e.first.first,e.first.second,e.second.size()); int n=0; for(auto&f:e.second){ if(n++>12) break; printf("   "); for(int i:f.first) printf(" %d",i); printf("   first height %d, %d numerals, e.g. %d\n",f.second[0],f.second[1],f.second[2]); } } }
