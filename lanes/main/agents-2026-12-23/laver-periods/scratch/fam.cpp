#include "lav.hpp"
// args: c rlo rhi mlo mhi : periods of row 1 at c*2^m+r
int main(int c,char**v){int k=atoi(v[1]),a=atoi(v[2]),b=atoi(v[3]),l=atoi(v[4]),h=atoi(v[5]);
 for(int r=a;r<=b;r++){printf("%d*2^m%+d:",k,r);for(int m=l;m<=h;m++){long n=(long)k*(1l<<m)+r;if(n<6){printf("  .");continue;}Table t(n);printf(" %2d",t.per(1));}puts("");fflush(stdout);}}
