// quads N: Laver table A_N. For every element p with critical index c and images e=p(c), t=p(e), s=p(t) (index of 2^k*odd is k; N means >= N):
// for each (c,e) the least s for each t. Reports pairs t1<t2 with w(t1)>w(t2) (a larger t allows a smaller s).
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
 map<pair<int,int>,map<int,int>> W;
 for(u p=1;p<M;p++){int c=ix(p),e=im(p,c);if(e>=N)continue;int t=im(p,e);if(t>=N)continue;int s=im(p,t);auto&m=W[{c,e}];auto it=m.find(t);if(it==m.end())m[t]=s;else it->second=min(it->second,s);}
 int bad=0,pairs=0,fin=0;
 for(auto&[k,m]:W){pairs++;bool f=false;int mn=N;for(auto&[t,s]:m)mn=min(mn,s);auto b=*m.begin();if(b.second<N)f=true;fin+=f;
  if(b.second>mn){bad++;printf("BAD c=%d e=%d:",k.first,k.second);for(auto&[t,s]:m)printf(" %d->%s%d",t,s==N?">=":"",s);puts("");}
  else if(f){printf("ok  c=%d e=%d:",k.first,k.second);for(auto&[t,s]:m)printf(" %d->%s%d",t,s==N?">=":"",s);puts("");}}
 printf("N=%d pairs (c,e) %d, with a finite least s %d, least t without the least s: %d\n",N,pairs,fin,bad);}
