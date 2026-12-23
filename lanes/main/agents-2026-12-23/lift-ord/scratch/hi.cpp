// LiftOrd: it is enough to look for P = X a (one row more than the common beginning X). hist[k]: all rows a that stood after the present first k rows and were replaced by smaller ones
#define NOMAIN
#include "one.cpp"
#include <random>
int main(int c,char**v){ L=atoi(v[1]); long N=atol(v[2]); int seed=atoi(v[3]),cut=atoi(v[4]); int mn=c>5?atoi(v[5]):8; mt19937 rng(seed); P st=getenv("START")?parse(getenv("START")):fam(L); if((int)st.size()>L)st.resize(L);
 VAR=0; P p=st; vector<vector<T>> h(L+2); long s=0,tests=0,bad=0,vs=0,lim=0,mxn=0; long nh=0,big=0;
 while(s<N){ s++; int cc=casev(p); P q; if(cc==0||(int)p.size()<mn){ if(!cut)break; p=st; for(auto&x:h)x.clear(); for(int w=rng()%40;w>0;w--){} continue; }
  if(cut&&(int)rng()%100<cut&&(int)p.size()>mn){ int d=1+rng()%min<int>(8,p.size()-mn+1); q=P(p.begin(),p.end()-min<int>(d,p.size()-2)); } else q=nxt(p,cc);
  size_t k=0; while(k<p.size()&&k<q.size()&&p[k]==q[k])k++; for(size_t j=k+1;j<h.size();j++)h[j].clear(); if(k<p.size())h[k].push_back(mk(P(p.begin(),p.begin()+k+1)));
  if(q.size()>k){ T t=mk(q); int hc=0; for(int i=3;i<=t.n;i++)if(t.kd[i]==1&&t.kd[t.pt[i]]==3)hc++; nh+=hc; big=max<long>(big,hc);
   for(size_t j=2;j<q.size();j++)for(auto&a:h[j]){ tests++; nodes=0; ff[1]=1;ff[2]=2; bool r=go(a,t,3); mxn=max(mxn,nodes); if(nodes>5000000)lim++; if(r){ bool V=a.v&&t.n>=a.n&&(t.kd[a.n]==3||t.kd[a.n]==4)&&t.pt[a.n]==a.n-1; if(V)vs++; else { bad++; if(bad<5)printf("BAD %s INTO %s\n",a.s.c_str(),t.s.c_str()); } } } }
  p=q; }
 printf("L %d seed %d steps %ld tests %ld bad %ld vstep %ld limit %ld maxnodes %ld, rows N over K: mean %.1f max %ld\n",L,seed,s,tests,bad,vs,lim,mxn,(double)nh/s,big); }
