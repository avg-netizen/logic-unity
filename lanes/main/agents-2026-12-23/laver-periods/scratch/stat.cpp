#include "lav.hpp"
// args: lo hi step : prints n t1 t2 t3 depth(4*4) t(4*4)
int main(int c,char**v){long a=atol(v[1]),b=atol(v[2]),s=atol(v[3]);for(long n=a;n<b;n+=s){Table t(n);int y=t.T(4,4);printf("%ld %d %d %d %d %d\n",n,t.per(1),t.per(2),t.per(3),(int)(n-y),t.per(y));}}
