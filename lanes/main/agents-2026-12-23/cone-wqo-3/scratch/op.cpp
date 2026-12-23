// laws after leaving out the "opening" rows: N u, u a K, when the next row jumps over it (F u, or a reference strictly between u and it)
#define NOMAIN
#define NOMAIN2
#include "su.cpp"
struct Z{int n; vector<int> p,d,num,o; vector<string> nm;};
Z red(const P&a){ T t=mk(a); Z z; vector<int> id(t.n+1,0),kp(t.n+1,1); for(int i=3;i<t.n;i++)if(t.kd[i]==1&&t.kd[t.pt[i]]==3){int u=t.pt[i]; if((t.kd[i+1]==4&&t.pt[i+1]==u)||(t.pt[i+1]>u&&t.pt[i+1]<i))kp[i]=0;}
 z.p.push_back(0);z.d.push_back(0);z.num.push_back(0);z.nm.push_back("");z.o.push_back(0); int c=0; for(int i=1;i<=t.n;i++)if(kp[i]){ id[i]=++c; z.o.push_back(i); int q=i<3?i-1:t.pt[i]; if(!kp[q]&&q>0)printf("child of opening! %s\n",t.s.c_str()); z.p.push_back(id[q]); z.d.push_back(i<3?0:z.d[id[q]]+1); z.num.push_back(num(t,i)); int k=t.kd[i]; bool nh=k==1&&t.kd[t.pt[i]]==3; z.nm.push_back(k==0?"R":nh?"N^":k==1?"N":k==2?"S":k==3?"K":k==4?"F":"V"); } z.n=c; return z; }
int main(int c,char**v){ L=atoi(v[1]); long N=atol(v[2]); mt19937 rng(atoi(v[3])); int cut=atoi(v[4]); int mn=8; P start=getenv("START")?parse(getenv("START")):fam(L); if((int)start.size()>L)start.resize(L); P p=start; map<string,long> cnt; map<string,string> ex; map<string,size_t> el; long tp=0;
 for(long st=0;st<N;st++){ int cc=casev(p); if(cc==0||(int)p.size()<3){ if(!cut)break; p=start;continue;} Z t=red(p); string s; for(size_t i=0;i<p.size();i++)s+=shp(p[i],i+1)+" "; 
  if(s.find('V')==string::npos){ tp++; auto add=[&](string k,int a,int b){ if(!cnt[k]++||s.size()<el[k]){el[k]=s.size();ex[k]="("+to_string(t.o[a])+","+to_string(t.o[b])+") "+s;} };
  for(int i=3;i<=t.n;i++)for(int j=t.p[i]+1;j<i;j++)if(t.p[j]<t.p[i])add("not a preorder "+t.nm[j]+" "+t.nm[i],j,i);
  for(int a=3;a<=t.n;a++)for(int q=a+1;q<=t.n;q++){ if(t.d[q]<t.d[a])break; if(t.num[a]>t.num[q])continue; bool ok=true; int r=t.p[q]; while(r>a&&ok){ if(t.num[r]<t.num[a])ok=false; r=t.p[r]; } if(!ok)continue; 
    string rel=t.d[q]==t.d[a]?"sib ":"deep "; if(t.d[q]==t.d[a]&&t.num[q]>t.num[a])add("SIB "+t.nm[a]+" "+t.nm[q],a,q);
    for(int i=1;q+i<=t.n;i++){ if(t.d[q+i]<=t.d[q])break; int da=t.d[a+i]-t.d[a],dq=t.d[q+i]-t.d[q]; if(da==dq&&t.num[a+i]==t.num[q+i])continue; if(dq>da||(dq==da&&t.num[q+i]>t.num[a+i]))add("SU "+rel+t.nm[a]+(t.num[a]==t.num[q]?" = ":" < ")+t.nm[q],a,q); break; } } }
  if(cut&&(int)rng()%100<cut&&p.size()>8)p.resize(p.size()-1-rng()%min<int>(6,p.size()-6)); else p=nxt(p,cc);} printf("L %d tapes %ld\n",L,tp); for(auto&x:cnt)printf("%-34s %ld  %s\n",x.first.c_str(),x.second,ex[x.first].substr(0,170).c_str()); }
