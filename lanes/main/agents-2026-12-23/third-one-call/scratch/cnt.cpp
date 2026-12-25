#include <cstdio>
#include <cstdlib>
int X[20],N;long cnt[20],cS[20],cE[20];
void go(int n,bool S,bool fl){ if(n>3){cnt[n]++; if(S){cS[n]++; if(X[n]>=n-2&&!fl)cE[n]++;}} if(n==N)return; int m=n+1;
 for(int a=3;a<m;a++){X[m]=a;go(m,S,false);} for(int b=3;b<m;b++)if(X[b]>=3){X[m]=b;go(m,S,false);} for(int z=3;z<m;z++)if(X[X[z]]>=3){X[m]=z;go(m,S,false);}
 for(int t=3;t<m;t++)if(X[X[t]]>=3)for(int z=t+1;z<m;z++){X[m]=z;go(m,true,true);} if(fl&&X[X[X[m-2]]]>=3){X[m]=m-1;go(m,S,false);} }
int main(int a,char**v){N=atoi(v[1]);X[0]=0;X[1]=0;X[2]=1;X[3]=2;go(3,false,false);for(int i=4;i<=N;i++)printf("%d all %ld with S %ld, end like a class tape %ld\n",i,cnt[i],cS[i],cE[i]);}
