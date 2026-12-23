#include "t3.h"
int main(int c,char**v){ L=atoi(v[1]); long N=atol(v[2]); mt19937 rng(atoi(v[3])); int cut=atoi(v[4]); int mn=atoi(v[5]); P start=getenv("START")?parse(getenv("START")):fam(L); if((int)start.size()>L)start.resize(L); P p=start; map<string,long> cnt; map<string,string> ex; map<string,size_t> el; set<string> seen; W3 pr; bool hp=false;
 for(long st=0;st<N;st++){ int cc=casev(p); if(cc==0||(int)p.size()<mn){p=start;hp=false;continue;} W3 t=mk3(p); T r0=mk(p); string s=r0.s; bool isv=r0.v;
  auto add=[&](string k,int a,int b){ if(!cnt[k]++||s.size()<el[k]){el[k]=s.size();ex[k]="("+to_string(a)+","+to_string(b)+") "+s;} };
  if(hp&&!isv){ int k=3; while(k<=t.n&&k<=pr.n&&t.d[k]==pr.d[k]&&t.num[k]==pr.num[k])k++; if(!(k>t.n||(k<=pr.n&&(t.d[k]<pr.d[k]||(t.d[k]==pr.d[k]&&t.num[k]<pr.num[k])))))add("ORDER",k,k); }
  if(!isv&&seen.insert(s).second){
  for(int i=3;i<=t.n;i++){ for(int j=t.p[i]+1;j<i;j++)if(t.p[j]<t.p[i])add("not a preorder "+t.nm[j]+" "+t.nm[i],j,i); if(t.cl[t.p[i]])add("over a closing row "+t.nm[i],t.p[i],i); if(t.nm[t.p[i]]=="R"&&t.num[i]>1)add("over R",t.p[i],i); if(t.nm[i]=="N^"&&!t.cl[i]&&r0.pt[i]==i-1)add("??",i,i); }
  for(int a=3;a<=t.n;a++)for(int q=a+1;q<=t.n;q++){ if(t.d[q]<t.d[a])break; if(t.num[a]>t.num[q]||t.num[a]==0)continue; bool ok=true; int r=t.p[q]; while(r>a&&ok){ if(t.num[r]<t.num[a])ok=false; r=t.p[r]; } if(!ok)continue; 
    string rel=t.d[q]==t.d[a]?"sib ":"deep "; if(t.d[q]==t.d[a]&&t.num[q]>t.num[a])add("SIB "+t.nm[a]+" "+t.nm[q],a,q);
    for(int i=1;q+i<=t.n;i++){ if(t.d[q+i]<=t.d[q])break; int da=t.d[a+i]-t.d[a],dq=t.d[q+i]-t.d[q]; if(da==dq&&t.num[a+i]==t.num[q+i])continue; if(dq>da||(dq==da&&t.num[q+i]>t.num[a+i]))add("SU "+rel+t.nm[a]+(t.num[a]==t.num[q]?" = ":" < ")+t.nm[q]+" at "+t.nm[a+i]+" / "+t.nm[q+i],a,q); break; } } }
  pr=t; hp=!isv; if((int)rng()%100<cut){p.resize(p.size()-1-rng()%min<int>(6,p.size()-6));} else p=nxt(p,cc);} printf("tapes %zu\n",seen.size()); for(auto&x:cnt)printf("%-44s %ld  %s\n",x.first.c_str(),x.second,ex[x.first].substr(0,170).c_str()); }
