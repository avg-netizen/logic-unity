#define NOMAIN
#include "one.cpp"
// third tree: a row N h directly after row h = K, or after F h, S h _ : "closing", hung on the row before, number CL
int CL=3000, CKONLY=0;
struct W3{int n; vector<int> p,num,d; vector<string> nm; vector<char> cl;};
W3 mk3(const P&a){ T t=mk(a); W3 u; u.n=t.n; u.p=t.pt; u.num.assign(t.n+1,0); u.d=u.num; u.cl.assign(t.n+1,0); u.nm.assign(t.n+1,"root"); vector<int> hd(t.n+1,0);
 for(int i=1;i<=t.n;i++){ string w=shp(a[i-1],i); int x=0,y=0; if(w.size()>1)sscanf(w.c_str()+1,"%d,%d",&x,&y); if(w[0]=='F'||w[0]=='S')hd[i]=x; if(w[0]=='K')hd[i]=i; }
 for(int i=3;i<=t.n;i++){ u.num[i]=num(t,i); int k=t.kd[i],z=t.pt[i]; bool nh=k==1&&t.kd[z]==3; u.nm[i]=k==0?"R":nh?"N^":k==1?"N":k==2?"S":k==3?"K":k==4?"F":"V"; if(nh&&hd[i-1]==z){u.cl[i]=1;u.p[i]=i-1;u.num[i]=CL;u.nm[i]="CLOSE";} u.d[i]=u.d[u.p[i]]+1; }
 return u; }
