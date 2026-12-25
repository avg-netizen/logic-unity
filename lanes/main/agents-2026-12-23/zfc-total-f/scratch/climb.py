import re
s=open('d.cpp').read()
main=s.index('int main'); body=s[:main]
body+='''
struct Res{int best,cnt,at;}; 
Res run(const T&X0,int m0,int steps,int cap){T p=X0; size_t w0=0; for(auto&r:p)w0=max(w0,r.s.size()); Res z{0,0,0}; for(int i=0;i<steps;i++){ if(!call(p,m0)||(int)p.size()>cap)break; map<int,set<int>> D; for(auto&r:p)if(r.s.size()>w0&&r.s.size()==(size_t)2*r.l+1)D[r.s[r.l]].insert(r.s[r.l-1]); int b=0,k=0; for(auto&d:D){if((int)d.second.size()>b){b=d.second.size();k=0;} if((int)d.second.size()==b)k++;} if(b>z.best||(b==z.best&&k>z.cnt)){z={b,k,i+1};} } return z;}
mt19937_64 g; int rnd(int k){return (int)(g()%k);}
R row(int i){int m=1+rnd(min(i,6)); V a(i); iota(a.begin(),a.end(),0); shuffle(a.begin(),a.end(),g); a.resize(m); if(rnd(3)==0){for(int x=0;x<=2;x++)a.push_back(x);} sort(a.begin(),a.end()); a.erase(unique(a.begin(),a.end()),a.end()); a.push_back(i);a.push_back(i+1); int z=a.size(); int l=z%2?(z-1)/2:z==4?1:z/2-rnd(2); return {a,l};}
int main(int c,char**v){ g.seed(atoi(v[1])); double S=atof(v[2]); int cap=atoi(v[3]),maxr=atoi(v[4]); auto t0=clock(); Res top{0,0,0};
 auto el=[&]{return (clock()-t0)/(double)CLOCKS_PER_SEC;}; 
 while(el()<S){ T X; Res b{0,0,0}; // find a start with 2
  while(el()<S){ T p{{{0,1,2},1},{{0,1,2,3},1}}; int k=6+rnd(5); while((int)p.size()<k)p.push_back(row(p.size()+1)); Res r=run(p,1+rnd(2),50,200); if(r.best>=2){X=p;b=r;break;} }
  int fail=0; while(el()<S&&fail<4000){ T Y=X; int q=rnd(4); if(q==0&&(int)Y.size()<maxr)Y.push_back(row(Y.size()+1)); else if(q==1&&Y.size()>5)Y.pop_back(); else {int i=2+rnd(Y.size()-2); Y[i]=row(i+1);} Res r{0,0,0}; for(int m=1;m<=3;m++){Res x=run(Y,m,120,cap); if(make_pair(x.best,x.cnt)>make_pair(r.best,r.cnt))r=x;}
   if(make_pair(r.best,min(r.cnt,9))>=make_pair(b.best,min(b.cnt,9))){ if(r.best>b.best)fail=0; else fail++; X=Y;b=r;} else fail++; }
  if(make_pair(b.best,b.cnt)>make_pair(top.best,top.cnt)){top=b; cout<<"tops "<<b.best<<" bottoms "<<b.cnt<<" at call "<<b.at<<": "<<show(X); for(int m=1;m<=5;m++){Res x=run(X,m,300,900); cout<<" m"<<m<<":"<<x.best;} cout<<endl;} } }
'''
open('climb.cpp','w').write(body)
