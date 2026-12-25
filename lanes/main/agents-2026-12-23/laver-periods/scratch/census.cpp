#include "lav.hpp"
// periods of row 1 for all n in [a,b]
int main(int c,char**v){int a=atoi(v[1]),b=atoi(v[2]);for(int n=a;n<=b;n++){Table t(n);printf("%d %d\n",n,t.per(1));}}
