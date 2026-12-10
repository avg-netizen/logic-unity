// Enumerate small strict separators across a pool of prefixes sharing a right factor.
#define main fixed_tuple_scan
#include "radix_cuts.cpp"
#undef main
#include <array>
#include <unordered_map>
#include <fstream>
struct Test {int a,b,u,v,quality;};
struct Pattern {int pos,neg; Test t;};
int main(int argc,char**argv){
  if(argc<7)return 1;
  int minOdd=argc>7?atoi(argv[7]):3;
  int cap=atoi(argv[1]),max3=atoi(argv[2]),base=atoi(argv[3]),rem=atoi(argv[4]),n=atoi(argv[5]),need=atoi(argv[6]);
  if(n>30 || (need!=3 && need!=4))return 2;
  vector<int> ps;for(int i=1;i<=n;i++)ps.push_back(base*i+rem);
  Tree tr((ps.back()+1)*cap);
  vector<Shape> shapes;
  for(int a=0,t=1;t<=cap;t*=2,++a)for(int b=0,s=t;b<=max3 && s<=cap;s*=3,++b)shapes.push_back({a,b,s});
  int all=(1<<n)-1;
  std::unordered_map<uint64_t,Test> pats;
  auto key=[](uint32_t p,uint32_t q){return (uint64_t(p)<<32)|q;};
  // Every mixed cut has a smaller numeric endpoint which reaches a larger one
  // at some row (the exceptional slope-crossing case is also covered by both anchor orientations).
  for(int anchor=0;anchor<n;anchor++){
    int p=ps[anchor];
    vector<vector<int>> specs((p+1)*cap);
    for(int ib=0;ib<(int)shapes.size();ib++)for(int y=p*shapes[ib].scale;y<(p+1)*shapes[ib].scale;y++)specs[y].push_back(ib);
    for(int ia=0;ia<(int)shapes.size();ia++){
      auto a=shapes[ia];
      for(int u=0;u<a.scale;u++){
        int x=p*a.scale+u;
        for(int y=tr.par[x];y;y=tr.par[y]){
          if(y>=(int)specs.size())continue;
          for(int ib:specs[y]){
            auto b=shapes[ib];int v=y-p*b.scale;
            if(y<x && ((int64_t(ps[0])*(a.scale-b.scale)+u-v)*(int64_t(ps.back())*(a.scale-b.scale)+u-v)>0))continue;
            if(tr.odds[x]-tr.odds[y]<(unsigned)std::max(0,b.b+minOdd))continue;
            int pos=1<<anchor,neg=0;
            int q=10000;
            for(int i=0;i<n;i++)if(i!=anchor){
              int X=ps[i]*a.scale+u,Y=ps[i]*b.scale+v;
              if(tr.desc(X,Y) && tr.odds[X]-tr.odds[Y]>=(unsigned)std::max(0,b.b+minOdd)){
                pos|=1<<i;q=std::min<int>(q,tr.odds[X]-tr.odds[Y]-b.b);
              }else if(tr.desc(Y,X) && tr.odds[Y]-tr.odds[X]>=(unsigned)std::max(0,a.b+minOdd)){
                neg|=1<<i;q=std::min<int>(q,tr.odds[Y]-tr.odds[X]-a.b);
              }
            }
            if(!neg || __builtin_popcount(pos|neg)<need)continue;
            q=std::min<int>(q,tr.odds[x]-tr.odds[y]-b.b);
            auto &h=pats[key(pos,neg)];
            if(q+15>h.quality)h={ia,ib,u,v,q+15};
          }
        }
      }
    }
  }
  std::cerr<<"patterns "<<pats.size()<<"\n";
  if(argc>8){
    std::ofstream d(argv[8]);
    for(auto [id,h]:pats){
      auto a=shapes[h.a],b=shapes[h.b];
      d<<(id>>32)<<" "<<(uint32_t)id<<" "<<a.a<<" "<<a.b<<" "<<h.u<<" "<<b.a<<" "<<b.b<<" "<<h.v<<"\n";
    }
  }
  std::array<int,4> sel{};
  int best=0;
  auto solve=[&](){
    int comb=(1<<need)-1;
    vector<Test> hits(1<<(need-1));
    vector<int> flips(hits.size());int done=0;
    for(auto [key,test]:pats){
      int ps=key>>32,ns=(int)key;
      int p=0,n=0;
      for(int i=0;i<need;i++){
        p|=((ps>>sel[i])&1)<<i;n|=((ns>>sel[i])&1)<<i;
      }
      if((n|p)!=comb || !n || !p)continue;
      int rev=!!(p&(1<<(need-1)));
      int m=rev?n:p;
      if(!hits[m].quality)done++;
      if(test.quality>hits[m].quality){hits[m]=test;flips[m]=rev;}
    }
    if(done>best){
      best=done;
      std::cerr<<"best "<<done<<" prefixes";for(int i=0;i<need;i++)std::cerr<<" "<<ps[sel[i]];std::cerr<<"\n";
    }
    if(done!=(1<<(need-1))-1)return false;
    std::cout<<"prefixes";for(int i=0;i<need;i++)std::cout<<" "<<ps[sel[i]];std::cout<<"\n";
    for(int m=1;m<(int)hits.size();m++){
      auto h=hits[m];auto a=shapes[h.a],b=shapes[h.b];int u=h.u,v=h.v;
      if(flips[m]){std::swap(a,b);std::swap(u,v);}
      std::cout<<m<<" "<<a.a<<" "<<a.b<<" "<<u<<" "<<b.a<<" "<<b.b<<" "<<v<<" "<<h.quality<<"\n";
    }
    return true;
  };
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){
    sel={i,j,k,0};
    if(need==3){if(solve())return 0;}
    else for(int l=k+1;l<n;l++){sel[3]=l;if(solve())return 0;}
  }
}
