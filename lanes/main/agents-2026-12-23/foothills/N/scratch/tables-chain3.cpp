// as tables-chain.cpp, but points of kinds 0, 1, 2 and leaves of kinds 0 to 3; starts: rows of leaves only (no contents).
// longest chain of new points, each made by a leaf that passed (a copy of) the one before; for each start, k0 further copies at kind 0, k at the others
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
#include <algorithm>
#include <functional>
using namespace std; struct L{int h,k,d;}; typedef vector<L> W; static int P[5]; static int mx;
static void step(W&w,int k0,int k){int n=w.size()-1,h=w[n].h,i=w[n].k;w.pop_back();
 if(i==0){if(h==0||!k0)return;int p=n-1;while(w[p].h>=h)p--;for(int c=0;c<k0;c++)for(int u=p;u<n;u++)w.push_back(w[u]);return;}
 int c=h,p=n-1,d=0;while(c>0){while(w[p].h>=c)p--;if(!(P[i]>>w[p].k&1))break;d=max(d,w[p].d);c--;}
 int q=n-1;while(q>=0&&w[q].h>=c)q--;int e=0,r=h+1-c;mx=max(mx,d+1);for(int t=0;t<k;t++){w.push_back({h+e,i-1,d+1});e+=r;for(int u=q+1;u<n;u++)w.push_back({w[u].h+e,w[u].k,w[u].d});}}
int main(int c,char**v){int n=atoi(v[1]);for(int i=1;i<=3;i++)P[i]=atoi(v[1+i]);int k0=atoi(v[5]),k=atoi(v[6]);long T=atol(v[7]);size_t M=atol(v[8]);W w;
 printf("P=%d %d %d k0=%d k=%d:",P[1],P[2],P[3],k0,k);
 function<void()>rec=[&](){if((int)w.size()==n){W x=w;long t=0;mx=0;while(!x.empty()&&t<T&&x.size()<M){step(x,k0,k);t++;}printf(" ");for(auto&l:w)putchar('0'+l.k);printf(":%d%s",mx,x.empty()?"":"+");return;}
  for(int q=0;q<4;q++){w.push_back({0,q,0});rec();w.pop_back();}};
 rec();puts("");}
