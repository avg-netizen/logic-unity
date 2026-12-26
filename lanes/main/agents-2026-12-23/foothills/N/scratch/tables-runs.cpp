#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
#include <functional>
using namespace std; typedef vector<int> W; static int P[4];
static inline int H(int c){return c>>2;} static inline int K(int c){return c&3;}
static string show(const W&w,size_t m=60){string s;int h=0;for(size_t i=0;i<w.size()&&i<m;i++){int g=H(w[i]);if(i){if(g>h)s+='(';for(;h>g;h--)s+=')';}s+=char('0'+K(w[i]));h=g;}return s;}
static void step(W&w,int k0,int k){int n=w.size()-1,h=H(w[n]),i=K(w[n]);w.pop_back();
 if(i==0){if(h==0||!k0)return;int p=n-1;while(H(w[p])>=h)p--;for(int c=0;c<k0;c++)for(int u=p;u<n;u++)w.push_back(w[u]);return;}
 int c=h,p=n-1;while(c>0){while(H(w[p])>=c)p--;if(!(P[i]>>K(w[p])&1))break;c--;}
 int q=n-1;while(q>=0&&H(w[q])>=c)q--;int d=0,r=h+1-c;for(int t=0;t<k;t++){w.push_back(4*(h+d)+i-1);d+=r;for(int u=q+1;u<n;u++)w.push_back(w[u]+4*d);}}
int main(int c,char**v){int n=atoi(v[1]);P[1]=atoi(v[2]);P[2]=atoi(v[3]);int k0=atoi(v[4]),k=atoi(v[5]);long T=atol(v[6]);size_t M=atol(v[7]);long fin=0,un=0,best=0;string bs;W w;
 function<void()>rec=[&](){if((int)w.size()==n){W x=w;long t=0;while(!x.empty()&&t<T&&x.size()<M){step(x,k0,k);t++;}if(x.empty()){fin++;if(t>best){best=t;bs=show(w);}}else{un++;if(un<=6)printf("  open %s t=%ld size %zu\n",show(w).c_str(),t,x.size());}return;}
  int m=w.empty()?0:H(w.back())+1;for(int h=0;h<=m;h++)for(int q=0;q<3;q++){w.push_back(4*h+q);rec();w.pop_back();}};
 rec();printf("size %d P1=%d P2=%d k0=%d k=%d: end %ld, not finished %ld, longest %ld from %s\n",n,P[1],P[2],k0,k,fin,un,best,bs.c_str());}
