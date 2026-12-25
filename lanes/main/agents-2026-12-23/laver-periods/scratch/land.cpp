#include "lav.hpp"
#include <map>
int main(int c,char**v){int m=atoi(v[1]),a=atoi(v[2]),b=atoi(v[3]);map<int,int>h,f;int q;{Table t(1<<m);q=t.per(1);}
 for(int k=a;k<=b;k+=2){Table t(k<<m);int p=t.per(1)/q;h[p]++;if(!f.count(p))f[p]=k;}
 printf("m=%d q=%d:",m,q);for(auto&x:h)printf("  %d landings:%d(first c=%d)",x.first,x.second,f[x.first]);puts("");}
