// Search for alternating values of a common padded suffix difference.
#define main fixed_cut_main
#include "radix_cuts.cpp"
#undef main
#include <unordered_map>
#include <tuple>
int main(int argc,char**argv){
 if(argc!=5) return 1;
 int k=atoi(argv[1]),h=atoi(argv[2]),maxs=atoi(argv[3]),order=atoi(argv[4]);
 int H=1;for(int i=0;i<h;i++)H*=3;
 int bound=(2<<k)*H*(1<<(31-__builtin_clz(maxs)))+maxs;
 Tree tr(bound);
 int best=0;
 for(int c=0;c<H;c++){
   auto num=[&](int p,int s){int q=1<<(31-__builtin_clz(s));return (H*p+c-1)*q+s;};
   // Only pairs comparable in the increasing numerical direction can furnish both signs.
   std::unordered_map<long long,int> hits;
   for(int p=1<<k;p<(2<<k);p++)for(int s=1;s<=maxs;s++){
     int x=num(p,s);
     for(int y=tr.par[x];y;y=tr.par[y]){
       if(y<=x || tr.odds[x]-tr.odds[y]<(unsigned)h)continue;
       int q0=H*p+c;
       int q=1;
       while((int64_t)q*q0<=y/2)q*=2;
       int t=y-q*(q0-1);
       if(t<q||t>=2*q||t>maxs)continue;
       long long key=(long long)s*(maxs+1)+t;
       if(++hits[key]!=2)continue;
       vector<int> ps;bool prev=false;
       for(int m=1<<k;m<(2<<k);m++){
         int X=num(m,s),Y=num(m,t);
         bool f=tr.desc(X,Y) && tr.odds[X]-tr.odds[Y]>=(unsigned)h;
         bool b=tr.desc(Y,X) && tr.odds[Y]-tr.odds[X]>=(unsigned)h;
         if(!f&&!b)continue;
         if(ps.empty()||prev!=f){prev=f;ps.push_back(m);}
       }
       if((int)ps.size()>best){
         best=ps.size();std::cerr<<"best "<<best<<" c "<<c<<" tails "<<s<<" "<<t<<"\n";
       }
       if((int)ps.size()>=order){
         std::cout<<h<<" "<<c<<" "<<s<<" "<<t<<" prefixes";for(auto m:ps)std::cout<<" "<<m;
         std::cout<<"\n";return 0;
       }
     }
   }
 }
}
