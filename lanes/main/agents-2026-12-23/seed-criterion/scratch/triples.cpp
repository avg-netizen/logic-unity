// triples N: Laver table A_N. For every c and e the least t with an element of critical index c that sends c to e and e to t (N means >= N).
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <map>
#include <algorithm>
using namespace std; typedef unsigned u;
int main(int c_,char**v){int N=atoi(v[1]);u M=1u<<N;vector<vector<u>> r(M+1);
 r[M].clear();                                   // M*b=b
 auto ap=[&](u a,u b)->u{ if(a==M) return b; auto&x=r[a]; return x[(b-1)%x.size()];};
 size_t tot=0;
 for(u a=M-1;a>=1;a--){vector<u> x;u y=a+1;x.push_back(y);while(y!=M){y=ap(y,a+1);x.push_back(y);} x.shrink_to_fit();tot+=x.size();r[a]=move(x);}
 fprintf(stderr,"N=%d entries %zu\n",N,tot);
 auto ix=[&](u x){return x==M?N:__builtin_ctz(x);};
 auto im=[&](u p,int k){return k>=N?N:ix(ap(p,1u<<k));};
 map<int,map<int,int>> L; for(u p=1;p<M;p++){int c=ix(p),e=im(p,c);if(e>=N)continue;int t=im(p,e);auto&m=L[c];auto it=m.find(e);if(it==m.end())m[e]=t;else it->second=min(it->second,t);}
 for(auto&[c,m]:L){printf("c=%d:",c);for(auto&[e,t]:m)printf(" %d->%s%d",e,t==N?">=":"",t);puts("");} return 0;}
