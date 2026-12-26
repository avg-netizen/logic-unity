// longest chain of new points, each made by a leaf that passed (a copy of) the one before; runs with k0 further copies at kind 0, k at the others
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
#include <algorithm>
#include <functional>
using namespace std; struct L{int h,k,d;}; typedef vector<L> W; static int P[4]; static int mx;
static void step(W&w,int k0,int k){int n=w.size()-1,h=w[n].h,i=w[n].k;w.pop_back();
 if(i==0){if(h==0||!k0)return;int p=n-1;while(w[p].h>=h)p--;for(int c=0;c<k0;c++)for(int u=p;u<n;u++)w.push_back(w[u]);return;}
 int c=h,p=n-1,d=0;while(c>0){while(w[p].h>=c)p--;if(!(P[i]>>w[p].k&1))break;d=max(d,w[p].d);c--;}
 int q=n-1;while(q>=0&&w[q].h>=c)q--;int e=0,r=h+1-c;mx=max(mx,d+1);for(int t=0;t<k;t++){w.push_back({h+e,i-1,d+1});e+=r;for(int u=q+1;u<n;u++)w.push_back({w[u].h+e,w[u].k,w[u].d});}}
int main(int c,char**v){int n=atoi(v[1]);P[1]=atoi(v[2]);P[2]=atoi(v[3]);int k0=atoi(v[4]),k=atoi(v[5]);long T=atol(v[6]);size_t M=atol(v[7]);long un=0;int best=0,bu=0;string bs,bv;W w;
 auto show=[](const W&w){string s;int h=0;for(size_t i=0;i<w.size();i++){if(i){if(w[i].h>h)s+='(';for(;h>w[i].h;h--)s+=')';}s+=char('0'+w[i].k);h=w[i].h;}for(;h>0;h--)s+=')';return s;};
 function<void()>rec=[&](){if((int)w.size()==n){W x=w;long t=0;mx=0;while(!x.empty()&&t<T&&x.size()<M){step(x,k0,k);t++;}if(x.empty()){if(mx>best){best=mx;bs=show(w);}}else{un++;if(mx>bu){bu=mx;bv=show(w);}}return;}
  int m=w.empty()?0:w.back().h+1;for(int h=0;h<=m;h++)for(int q=0;q<3;q++){w.push_back({h,q,0});rec();w.pop_back();}};
 rec();printf("size %d P1=%d P2=%d k0=%d k=%d: longest chain in ended runs %d (%s), in %ld others %d (%s)\n",n,P[1],P[2],k0,k,best,bs.c_str(),un,bu,bv.c_str());}
