// lawful N: all lawful linked tapes (law of FastShape, all rows after the stem of the forms of a block) with at most N rows that contain a row S; printed as U
#include <cstdio>
#include <cstdlib>
#include <string>
using namespace std;
enum{B,R,Nn,K,F,S,V}; int k[20],a[20],t2[20],N;long cnt[20],all[20]; bool print;
int pt(int n){switch(k[n]){case B:return n-1;case R:return 2;case V:return n-1;default:return a[n];}}
bool key(int t){return k[t]==K&&k[a[t]]!=F;}
bool over(int b,int n){for(int i=b+1;i<n;i++)if(pt(i)<b)return false;return true;}
bool sp(int q,int s){while(true){if(q==s)return true;if(k[q]==F&&a[q]==s)return true;if(k[q]==Nn||k[q]==S){q=a[q];continue;}return false;}}
bool top(int q,int t){while(true){if(k[q]==F&&a[q]==t)return true;if(k[q]==Nn||k[q]==K||k[q]==F||k[q]==S){q=a[q];continue;}return false;}}
bool fre(int x,int n){if(k[x]==V)return false;if(k[x]==K&&k[a[x]]==F)return false;if(k[x]==S&&x+1<n&&k[x+1]==V)return false;for(int i=x+1;i<n;i++)if(!(x<=pt(i)||(sp(x,pt(i))&&k[i]!=K)))return false;return true;}
string row(int n){char b[99];int p=pt(n);switch(k[n]){case Nn:sprintf(b,"0,1,2,%d,%d,%d/3",p,n,n+1);break;case K:sprintf(b,"%d,%d,%d,%d/1",pt(p),p,n,n+1);break;case F:sprintf(b,"%d,%d,%d,%d,%d/2",pt(pt(p)),pt(p),p,n,n+1);break;
 case S:{int t=t2[n];sprintf(b,"%d,%d,%d,%d,%d,%d/3",pt(pt(t)),pt(t),t,p,n,n+1);break;} default:{int q=pt(n-2);sprintf(b,"%d,%d,%d,%d,%d,%d,%d/3",pt(pt(q)),pt(q),q,n-2,n-1,n,n+1);}}return b;}
void go(int n,bool s,string u){ if(n>3){all[n]++;if(s){cnt[n]++;if(print)puts(u.c_str());}} if(n==N)return;int m=n+1; auto nx=[&](int kk,int x,int t){k[m]=kk;a[m]=x;t2[m]=t;go(m,s||kk==S,u+(u.empty()?"":" ")+row(m));};
 for(int x=3;x<m;x++)if(fre(x,m))nx(Nn,x,0);
 for(int b=3;b<m;b++)if((k[b]==Nn||k[b]==F||k[b]==S)&&over(b,m)&&(k[b]!=F||m==b+1)&&!(b+1<m&&k[b+1]==V)&&pt(b)>=3)nx(K,b,0);
 for(int z=3;z<m;z++)if(key(z)&&over(z,m)&&pt(pt(z))>=3)nx(F,z,0);
 for(int t=3;t<m;t++)if(key(t)&&over(t,m)&&pt(pt(t))>=3)for(int z=t+1;z<m;z++)if(top(z,t)&&fre(z,m))nx(S,z,t);
 if(k[m-1]==S&&a[m-1]==m-2&&k[m-2]==F&&a[m-2]==t2[m-1])nx(V,m-1,0);}
int main(int c,char**v){N=atoi(v[1]);print=c>2;k[1]=k[2]=B;k[3]=R;go(3,false,"");if(!print)for(int i=4;i<=N;i++)printf("%d lawful %ld, with S %ld\n",i,all[i],cnt[i]);}
