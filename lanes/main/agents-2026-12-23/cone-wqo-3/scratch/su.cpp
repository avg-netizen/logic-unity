// laws in the second tree: N of a head hangs on the last F/S row of that head on the way from the row before
#define NOMAIN
#include "one.cpp"
struct U{int n; vector<int> p,d,k,num; vector<string> nm;};
U mk2(const P&a){ T t=mk(a); U u; u.n=t.n; u.p=t.pt; u.d.assign(t.n+1,0); u.k=t.kd; u.num.assign(t.n+1,0); u.nm.assign(t.n+1,"root"); vector<int> hd(t.n+1,0);
 for(int i=1;i<=t.n;i++){ string w=shp(a[i-1],i); int x=0,y=0; if(w.size()>1)sscanf(w.c_str()+1,"%d,%d",&x,&y); if(w[0]=='F'||w[0]=='S')hd[i]=x; }
 for(int i=3;i<=t.n;i++){ int z=t.pt[i]; bool nh=t.kd[i]==1&&t.kd[z]==3; if(nh){ int q=i-1; while(q>z&&hd[q]!=z)q=t.pt[q]; if(q<z)q=z; u.p[i]=q; } u.d[i]=u.d[u.p[i]]+1; int k=t.kd[i]; u.num[i]=k==0?0:nh?1:k==1?2:k==2?t.lv[i]+1:k<=4?1000:2000; u.nm[i]=k==0?"R":nh?"N^":k==1?"N":k==2?"S":k==3?"K":k==4?"F":"V"; }
 return u; }
#ifndef NOMAIN2
int main(int c,char**v){ L=atoi(v[1]); long N=atol(v[2]); mt19937 rng(atoi(v[3])); int cut=atoi(v[4]); int mn=atoi(v[5]); P start=getenv("START")?parse(getenv("START")):fam(L); P p=start; map<string,long> cnt; map<string,string> ex; map<string,size_t> el; set<string> seen;
 for(long st=0;st<N;st++){ int cc=casev(p); if(cc==0||(int)p.size()<mn){p=start;continue;} U t=mk2(p); string s; for(size_t i=0;i<p.size();i++)s+=shp(p[i],i+1)+" "; 
  if(s.find('V')==string::npos&&seen.insert(s).second){ auto add=[&](string k,int a,int b){ if(!cnt[k]++||s.size()<el[k]){el[k]=s.size();ex[k]="("+to_string(a)+","+to_string(b)+") "+s;} };
  for(int i=3;i<=t.n;i++)for(int j=t.p[i]+1;j<i;j++)if(t.p[j]<t.p[i])add("not a preorder "+t.nm[j]+" "+t.nm[i],j,i);
  for(int a=3;a<=t.n;a++)for(int q=a+1;q<=t.n;q++){ if(t.d[q]<t.d[a])break; if(t.num[a]>t.num[q])continue; bool ok=true; int r=t.p[q]; while(r>a&&ok){ if(t.num[r]<t.num[a])ok=false; r=t.p[r]; } if(!ok)continue; 
    string rel=t.d[q]==t.d[a]?"sib ":"deep "; if(t.d[q]==t.d[a]&&t.num[q]>t.num[a])add("SIB "+t.nm[a]+" "+t.nm[q],a,q);
    for(int i=1;q+i<=t.n;i++){ if(t.d[q+i]<=t.d[q])break; int da=t.d[a+i]-t.d[a],dq=t.d[q+i]-t.d[q]; if(da==dq&&t.num[a+i]==t.num[q+i])continue; if(dq>da||(dq==da&&t.num[q+i]>t.num[a+i]))add("SU "+rel+t.nm[a]+(t.num[a]==t.num[q]?" = ":" < ")+t.nm[q],a,q); break; } } }
  if((int)rng()%100<cut)p.resize(p.size()-1-rng()%min<int>(6,p.size()-6)); else p=nxt(p,cc);} printf("tapes %zu\n",seen.size()); for(auto&x:cnt)printf("%-34s %ld  %s\n",x.first.c_str(),x.second,ex[x.first].substr(0,150).c_str()); }
#endif
