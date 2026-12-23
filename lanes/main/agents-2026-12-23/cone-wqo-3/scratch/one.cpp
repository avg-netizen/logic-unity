// one-way maps (LiftEmb and variants) between all early tapes with at most L rows, against the order of the walk
#include "base.h"
int VAR; 
struct T{int n; vector<int> pt,kd,lv; string s; bool v;}; // kind 0 B/R 1 N 2 S 3 K 4 F 5 V 6 N of a head
T mk(const P&a){ T t; t.n=a.size(); t.v=false; t.pt.assign(t.n+1,0); t.kd=t.lv=t.pt; vector<int> tt(t.n+1),hl(t.n+1); vector<char> K0(t.n+1);
 for(int i=1;i<=t.n;i++){ string w=shp(a[i-1],i); t.s+=w+" "; char k=w[0]; int x=0,y=0; if(w.size()>1)sscanf(w.c_str()+1,"%d,%d",&x,&y); K0[i]=k;
  if(k=='B'){t.pt[i]=i-1;} else if(k=='R'){t.pt[i]=2;} else if(k=='N'){t.pt[i]=x;t.kd[i]=1;t.lv[i]=1;} else if(k=='K'){t.pt[i]=x;t.kd[i]=3; hl[i]=K0[x]=='S'?hl[tt[x]]+1:1;} else if(k=='F'){t.pt[i]=x;t.kd[i]=4;} else if(k=='S'){tt[i]=x;t.pt[i]=y;t.kd[i]=2;t.lv[i]=hl[x]+1;} else {t.pt[i]=i-1;t.kd[i]=5;t.v=true;}
 } return t; }
int num(const T&a,int i){ int k=a.kd[i]; return k==0?0:k<=2?a.lv[i]:k<=4?1000:2000; }
bool okk(const T&a,int i,const T&b,int q){ int ka=a.kd[i],kb=b.kd[q]; 
 if(VAR==0) return num(a,i)<=num(b,q); // LiftEmb
 if(VAR==1) return ka==kb&&(ka!=2||a.lv[i]<=b.lv[q]); // kinds kept
 if(VAR==2) return ka==kb&&a.lv[i]==b.lv[q]; 
 if(VAR==3) return num(a,i)==num(b,q); // NestEmb
 return false;}
long nodes; int ff[200];
bool go(const T&a,const T&b,int i){ if(i>a.n)return true; if(++nodes>5000000)return false; int z=a.pt[i],fz=z<2?z:ff[z]; int A=num(a,i); for(int q=max(ff[i-1]+1,3);q<=b.n-(a.n-i);q++){ if(!okk(a,i,b,q))continue; int r=b.pt[q]; while(r>fz&&r>=3&&num(b,r)>=A)r=b.pt[r]; if(r!=fz)continue; ff[i]=q; if(go(a,b,i+1))return true; } return false; }
bool emb(const T&a,const T&b){ if(a.n>b.n)return false; nodes=0; ff[1]=1;ff[2]=2; bool r=go(a,b,3); if(nodes>5000000)puts("LIMIT"); return r; }
#ifndef NOMAIN
int main(int c,char**v){ L=atoi(v[1]); VAR=atoi(v[2]); int show=atoi(v[3]); int mx=c>4?atoi(v[4]):1<<30; P p=getenv("START")?parse(getenv("START")):fam(L); if((int)p.size()>L)p.resize(L); vector<P> names; P prev; long st=0;
 for(;;){ int cc=casev(p); st++; size_t com=0; while(com<p.size()&&com<prev.size()&&p[com]==prev[com])com++; for(size_t k=prev.size()?prev.size()-1:0;k>=max<size_t>(com,2)&&k<prev.size();k--){ if(k>com||p.size()==com)names.push_back(P(prev.begin(),prev.begin()+k)); if(!k)break;} prev=p; if(cc==0||st>50000000)break; p=nxt(p,cc);} 
 vector<T> ts; P last; for(auto&a:names)if(!(a==last)){ts.push_back(mk(a));last=a;} if((int)ts.size()>mx)ts.resize(mx); int N=ts.size(); long good=0,bad=0; vector<pair<int,string>> bd;
 for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(i!=j&&emb(ts[i],ts[j])){ if(i>j)good++; else{bad++; bd.push_back({ts[i].n+ts[j].n,ts[i].s+" INTO "+ts[j].s});}}
 sort(bd.begin(),bd.end()); printf("L %d VAR %d names %d good %ld bad %ld\n",L,VAR,N,good,bad); for(int k=0;k<show&&k<(int)bd.size();k++)puts(bd[k].second.c_str()); }
#endif
