// longest chain of new points, leaves may fall away freely (one raised copy a call; a leaf of kind 0 may make up to SIDE copies beside): search over words up to M letters, complete if no limit is hit
// usage: best WORD P1 P2 P3 M cap [keep side]; levels: all words with chain length c, in the order of c;
// keep: go on from each level only with the KEEP words with the greatest 20*(letters 2) - 7*length (a lower bound then)
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
#include <unordered_set>
#include <algorithm>
using namespace std; struct L{int h,k,d;}; typedef vector<L> W; static int P[6];
static string key(const W&w){string s;for(auto&l:w){s.push_back(l.h);s.push_back(l.k);s.push_back(l.d);}return s;}
static string show(const W&w){string s;int h=0;for(size_t i=0;i<w.size();i++){if(i){if(w[i].h>h)s+='(';for(;h>w[i].h;h--)s+=')';}s+=char('0'+w[i].k);h=w[i].h;}for(;h>0;h--)s+=')';return s;}
int main(int c,char**v){W w;int h=0;for(char*s=v[1];*s;s++){if(*s=='(')h++;else if(*s==')')h--;else w.push_back({h,*s-'0',0});}
 for(int i=1;i<=3;i++)P[i]=atoi(v[1+i]);size_t M=atoi(v[5]);size_t cap=atol(v[6]);size_t keep=c>7?atol(v[7]):0;int side=c>8?atoi(v[8]):0;
 vector<vector<W>> lev(400);vector<unordered_set<string>> seen(400);lev[0].push_back(w);seen[0].insert(key(w));int best=0;W bw=w;bool cut=false;
 for(int m=0;m<399&&!(lev[m].empty()&&m>best);m++){auto&Q=lev[m];if(keep&&Q.size()>keep){cut=true;stable_sort(Q.begin(),Q.end(),[](const W&a,const W&b){auto f=[](const W&w){int s=0;for(auto&l:w)if(l.k==2)s+=20;return s-7*(int)w.size();};return f(a)>f(b);});Q.resize(keep);}
  for(size_t z=0;z<Q.size();z++){W x=Q[z];if(x.empty())continue;int n=x.size()-1,hh=x[n].h,i=x[n].k;x.pop_back();
   auto put=[&](int e,const W&y){if(seen[e].size()>=cap){cut=true;return;}if(seen[e].insert(key(y)).second){lev[e].push_back(y);if(e>best){best=e;bw=y;}}};
   if(!x.empty()){W y=x; if(y.size()&&true)put(m,y);} if(i==0){if(hh==0||!side)continue;int p=n-1;while(x[p].h>=hh)p--;W y=x;for(int t=0;t<side&&(int)y.size()<=(int)M;t++){for(int u=p;u<n;u++)y.push_back(x[u]);if(y.size()<=M)put(m,y);else cut=true;}continue;}
   int cc=hh,p=n-1,d=0;while(cc>0){while(x[p].h>=cc)p--;if(!(P[i]>>x[p].k&1))break;d=max(d,x[p].d);cc--;}
   int q=n-1;while(q>=0&&x[q].h>=cc)q--;int r=hh+1-cc;if(n+(n-q)>(int)M){cut=true;continue;}
   W y=x;y.push_back({hh,i-1,d+1});for(int u=q+1;u<n;u++)y.push_back({x[u].h+r,x[u].k,x[u].d});put(max(m,d+1),y);}
  vector<W>().swap(Q);seen[m].clear();}
 printf("%s P=%d %d %d, words up to %zu%s: longest chain %d, reached at %s\n",v[1],P[1],P[2],P[3],M,cut?"":" (never cut off)",best,show(bw).c_str());}
