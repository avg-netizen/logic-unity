// next rows after prefixes, by random walk; prints for prefixes given as strings
#define NOMAIN
#include "one.cpp"
int main(int c,char**v){ L=atoi(v[1]); long N=atol(v[2]); P p=fam(L); P st0=p; mt19937 rng(1); map<string,map<string,int>> nx; vector<string> pre; for(int i=3;i<c;i++)pre.push_back(string(v[i])+" ");
 for(long st=0;st<N;st++){ int cc=casev(p); if(!cc||p.size()<8){p=st0;continue;} T t=mk(p); for(auto&s:pre)if(t.s.compare(0,s.size(),s)==0&&t.s.size()>s.size()){ string r=t.s.substr(s.size()); nx[s][r.substr(0,r.find(' '))]++; } if(rng()%12==0)p.resize(p.size()-1-rng()%min<int>(5,p.size()-6)); else p=nxt(p,cc); }
 for(auto&s:pre){ printf("%s:",s.c_str()); for(auto&x:nx[s])printf(" %s",x.first.c_str()); puts(""); } }
