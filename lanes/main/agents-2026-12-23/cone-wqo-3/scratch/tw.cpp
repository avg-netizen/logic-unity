// relation in the second tree (mk2), against the lexicographic order; and whether it is contained in LiftEmb. V=1: with rows V, condition: number of the row before V is kept
#define NOMAIN
#define NOMAIN2
#include "su.cpp"
int VK; // 1: V condition
int lex(const T&a,const T&b){ for(int i=3;;i++){ if(i>a.n)return i>b.n?0:-1; if(i>b.n)return 1; if(a.pt[i]!=b.pt[i])return a.pt[i]<b.pt[i]?-1:1; int x=num(a,i),y=num(b,i); if(x!=y)return x<y?-1:1; } }
struct Z{T t;U u;};
bool g2(const vector<int>&pa,const vector<int>&na,int n,const vector<int>&pb,const vector<int>&nb,int m,int i,bool vk){ if(i>n)return true; if(++nodes>3000000)return false; int z=pa[i],fz=z<2?z:ff[z],A=na[i]; for(int q=max(ff[i-1]+1,3);q<=m-(n-i);q++){ if(nb[q]<A)continue; if(vk&&A==2000&&na[i-1]!=nb[q-1])continue; int r=pb[q]; while(r>fz&&r>=3&&nb[r]>=A)r=pb[r]; if(r!=fz)continue; ff[i]=q; if(g2(pa,na,n,pb,nb,m,i+1,vk))return true; } return false; }
vector<int> nv(const T&t){ vector<int> v(t.n+1,0); for(int i=1;i<=t.n;i++)v[i]=num(t,i); return v; }
int main(int c,char**v){ L=atoi(v[1]); int cnt=atoi(v[2]); mt19937 rng(atoi(v[3])); int cut=atoi(v[4]); int mn=atoi(v[5]); int wantV=getenv("V")?atoi(getenv("V")):0; P start=getenv("START")?parse(getenv("START")):fam(L); if((int)start.size()>L)start.resize(L); P p=start; map<string,Z> col; long st=0;
 while((int)col.size()<cnt&&st<20000000){ st++; int cc=casev(p); if(cc==0||(int)p.size()<mn){p=start;continue;} if((int)rng()%100<cut)p.resize(p.size()-1-rng()%min<int>(6,p.size()-6)); else p=nxt(p,cc); if((int)p.size()<mn)continue; if(rng()%3==0||wantV==2){T w=mk(p); if(wantV==2?w.v:(wantV||!w.v))col[w.s]={w,mk2(p)};} }
 vector<Z> ts; for(auto&x:col)ts.push_back(x.second); int N=ts.size(); vector<vector<int>> n1; for(auto&z:ts)n1.push_back(nv(z.t));
 long g[4]={0},b[4]={0},notin=0; map<int,vector<pair<int,string>>> bd; string ni;
 for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(i!=j&&ts[i].t.n<=ts[j].t.n){ const Z&a=ts[i],&q=ts[j]; bool r[4]; ff[1]=1;ff[2]=2;
   nodes=0; r[0]=g2(a.t.pt,n1[i],a.t.n,q.t.pt,n1[j],q.t.n,3,false); nodes=0; r[1]=wantV?g2(a.t.pt,n1[i],a.t.n,q.t.pt,n1[j],q.t.n,3,true):false; nodes=0; r[2]=g2(a.u.p,a.u.num,a.t.n,q.u.p,q.u.num,q.t.n,3,wantV); nodes=0; r[3]=g2(a.u.p,n1[i],a.t.n,q.u.p,n1[j],q.t.n,3,wantV);
   int lx=lex(a.t,q.t); for(int k=0;k<4;k++)if(r[k]){ if(lx<=0)g[k]++; else {b[k]++; bd[k].push_back({a.t.n+q.t.n,a.t.s+" INTO "+q.t.s});} } if(r[2]&&!r[0]){notin++; if(ni.empty()||ni.size()>a.t.s.size()+q.t.s.size()+6)ni=a.t.s+" INTO "+q.t.s;} }
 const char*nm[4]={"raw","raw+Vcond","tree2,num2","tree2,num"}; printf("L %d tapes %d\n",L,N); for(int k=0;k<4;k++){ sort(bd[k].begin(),bd[k].end()); printf("%s good %ld bad %ld\n",nm[k],g[k],b[k]); for(int s=0;s<2&&s<(int)bd[k].size();s++)printf("   %s\n",bd[k][s].second.c_str()); } printf("tree2 not in raw %ld  %s\n",notin,ni.c_str()); }
