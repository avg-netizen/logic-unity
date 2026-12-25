#include "lav.hpp"
// pattern of 1*b in S_{cQ}: block index as distance from the top block
int main(int c,char**v){int m=atoi(v[1]),a=atoi(v[2]),b=atoi(v[3]);int Q=1<<m;
 for(int k=a;k<=b;k+=2){Table t(k*Q);int p=t.per(1);printf("%d %d :",k,p);for(int i=1;i<=p;i++){int x=t.T(1,i);int j=(x+Q-1)/Q;int d=k-j; if(j<=3)printf(" b%d",j);else if(d<=30)printf(" %d",d);else printf(" *%d",j);}puts("");}}
