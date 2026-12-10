// Enumerate integer ancestry cuts for arbitrary mixed-radix suffix slopes.
// An ancestry match nominates a path. The independent verifier replays words.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <vector>
using std::vector;
using std::uint32_t;
struct Shape {int a,b,scale;};
struct Witness {Shape a,b; int u,v; int score=0;};
static uint64_t step(uint64_t x){return x%2 ? (3*x+1)/2 : x/2;}
struct Tree {
  vector<uint32_t> par,in,out,odds;
  Tree(int N):par(N+1),in(N+1),out(N+1),odds(N+1){
    vector<uint32_t> child(N+1),sib(N+1);
    for(int i=2;i<=N;i++){
      uint64_t y=i;int odd=0;
      do {odd+=y%2;y=step(y);} while(y>(uint64_t)N);
      par[i]=y;odds[i]=odd;sib[i]=child[y];child[y]=i;
    }
    uint32_t serial=0;
    vector<int> st{1};
    while(!st.empty()){
      int i=st.back();st.pop_back();
      if(i<0){out[-i]=serial;continue;}
      in[i]=++serial;st.push_back(-i);
      for(int j=child[i];j;j=sib[j]){odds[j]+=odds[i];st.push_back(j);}
    }
    if(serial!=(unsigned)N)std::abort();
  }
  bool desc(int x,int y)const{return in[y]<=in[x] && in[x]<=out[y];}
};
int main(int argc,char**argv){
  if(argc<6)return 1;
  int cap=atoi(argv[1]),max3=atoi(argv[2]),oddmin=atoi(argv[3]);
  vector<int> ps;for(int i=4;i<argc;i++)ps.push_back(atoi(argv[i]));
  int n=ps.size(),p=ps[0], bound=(*std::max_element(ps.begin(),ps.end())+1)*cap;
  Tree tr(bound);vector<Shape> shapes;
  for(int a=0,t=1;t<=cap;t*=2,++a)for(int b=0,s=t;b<=max3&&s<=cap;s*=3,++b)shapes.push_back({a,b,s});
  std::sort(shapes.begin(),shapes.end(),[](auto a,auto b){return a.scale<b.scale;});
  vector<vector<int>> specs(bound+1);
  for(int j=0;j<(int)shapes.size();j++)
    for(int i=p*shapes[j].scale;i<(p+1)*shapes[j].scale;i++)specs[i].push_back(j);
  vector<Witness> hits(1<<n);long long tests=0;
  for(auto a:shapes)for(int u=0;u<a.scale;u++){
    int x=p*a.scale+u;
    for(int y=tr.par[x];y;y=tr.par[y])for(auto ib:specs[y]){
      auto b=shapes[ib];int v=y-p*b.scale;
      if(tr.odds[x]-tr.odds[y]<(unsigned)std::max(oddmin,b.b))continue;
      int m=1, minO=tr.odds[x]-tr.odds[y];++tests;
      for(int i=1;i<n;i++){
        int X=ps[i]*a.scale+u,Y=ps[i]*b.scale+v;
        if(X==Y){m=0;break;}
        if(tr.desc(X,Y)&&tr.odds[X]-tr.odds[Y]>=(unsigned)std::max(oddmin,b.b)){
          m|=1<<i; minO=std::min<int>(minO,tr.odds[X]-tr.odds[Y]);
        }else if(tr.desc(Y,X)&&tr.odds[Y]-tr.odds[X]>=(unsigned)std::max(oddmin,a.b)){
          minO=std::min<int>(minO,tr.odds[Y]-tr.odds[X]);
        }else{m=0;break;}
      }
      if(m && minO+1>hits[m].score)hits[m]={a,b,u,v,minO+1};
    }
  }
  std::cerr<<"bound "<<bound<<" tests "<<tests<<"\n";
  for(int m=1;m<(1<<n);m+=2)if(hits[m].score){
    auto h=hits[m];
    std::cout<<m<<" "<<h.a.a<<" "<<h.a.b<<" "<<h.u<<" "<<h.b.a<<" "<<h.b.b<<" "<<h.v<<" "<<h.score-1<<"\n";
  }
  return 0;
}
