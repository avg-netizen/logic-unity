// pat.cpp: patterns of order 2 (<=, <=1, <=2) and coverings (injective, keep <, <=1, <=2; nothing is reflected).  [computation]
// A: terms over c,g,h,f (each gadget choice) -> patterns: "embedded" against "covered".  B: all patterns of the class N2: value v monotone, term map q reflects.
#include <bits/stdc++.h>
using namespace std;
struct Pat{int n; vector<vector<char>> r1,r2;};            // r[i][j]: i<=_k j
static Pat pt(){Pat p;p.n=1;p.r1=p.r2={{1}};return p;}
static bool lawful(const Pat&p){int n=p.n; for(int i=0;i<n;i++)for(int j=0;j<n;j++){ if(p.r1[i][j]&&j<i)return 0; if(p.r2[i][j]&&!p.r1[i][j])return 0; if(i==j&&(!p.r1[i][i]||!p.r2[i][i]))return 0;
  for(int k=0;k<n;k++){ if(p.r1[i][j]&&p.r1[j][k]&&!p.r1[i][k])return 0; if(p.r2[i][j]&&p.r2[j][k]&&!p.r2[i][k])return 0; if(i<=j&&j<=k&&p.r1[i][k]&&!p.r1[i][j])return 0; if(p.r1[i][j]&&p.r1[j][k]&&p.r2[i][k]&&!p.r2[i][j])return 0;}} return 1;}
static bool cov(const Pat&p,const Pat&q){ if(p.n>q.n)return 0; vector<int> h(p.n); function<bool(int,int)> go=[&](int i,int lo)->bool{ if(i==p.n)return 1; for(int x=lo;x<=q.n-(p.n-i);x++){bool ok=1; for(int j=0;j<i&&ok;j++){ if(p.r1[j][i]&&!q.r1[h[j]][x])ok=0; if(p.r2[j][i]&&!q.r2[h[j]][x])ok=0;} if(ok){h[i]=x; if(go(i+1,x+1))return 1;}} return 0;}; return go(0,0);}
// blocks: concatenation with marks
struct Bld{Pat p; Bld(){p.n=0;} int add(const Pat&a){int s=p.n,m=s+a.n; for(auto&v:p.r1)v.resize(m,0); for(auto&v:p.r2)v.resize(m,0); for(int i=0;i<a.n;i++){vector<char>x(m,0),y(m,0); for(int j=0;j<a.n;j++){x[s+j]=a.r1[i][j];y[s+j]=a.r2[i][j];} p.r1.push_back(x);p.r2.push_back(y);} p.n=m; return s;} };
struct T{int o; vector<int> a; int sz;}; vector<T> ts; map<pair<int,vector<int>>,int> tid; 
static int mk(int o,vector<int>a){auto k=make_pair(o,a);auto it=tid.find(k);if(it!=tid.end())return it->second;int s=1;for(int x:a)s+=ts[x].sz;ts.push_back({o,a,s});return tid[k]=ts.size()-1;}
map<pair<int,int>,char> em; static bool emb(int s,int t){auto k=make_pair(s,t);auto it=em.find(k);if(it!=em.end())return it->second;bool r=0;for(int x:ts[t].a)if(emb(s,x)){r=1;break;} if(!r&&ts[s].o==ts[t].o){r=1;for(size_t i=0;i<ts[s].a.size();i++)if(!emb(ts[s].a[i],ts[t].a[i])){r=0;break;}} return em[k]=r;}
// gadgets. f: a P b P' b' P''   (b,b' above a in <=2, maximal in <=1);  h: a P b P' (b <=1 P');  g mode 0: a b P (b <=1 P);  g mode 1: a b P b' (b <=1 P only);  mode 2 (control): plain a P
static Pat gad(int o,vector<Pat> a,int gm){ if(o==0)return pt(); Bld b; int r=b.add(pt()); vector<int> two; vector<array<int,3>> one; auto P=[&](int i){int s=b.add(a[i]);return make_pair(s,b.p.n);};
  if(o==3){P(0);two.push_back(b.add(pt()));P(1);two.push_back(b.add(pt()));P(2);}
  if(o==2){P(0);int x=b.add(pt());two.push_back(x);auto s=P(1);one.push_back({x,s.first,s.second});}
  if(o==1){ if(gm==2)P(0); else{int x=b.add(pt());two.push_back(x);auto s=P(0);one.push_back({x,s.first,s.second}); if(gm==1)two.push_back(b.add(pt()));}}
  for(int j=0;j<b.p.n;j++)b.p.r1[r][j]=1; for(int x:two)b.p.r2[r][x]=1; for(auto&u:one)for(int j=u[1];j<u[2];j++)b.p.r1[u[0]][j]=1; return b.p;}
static void partA(string sig,int gm,int N,string name){ ts.clear();tid.clear();em.clear(); vector<vector<int>> by(N+1); by[1].push_back(mk(0,{}));
  for(int s=2;s<=N;s++){ if(sig.find('g')!=string::npos)for(int x:by[s-1])by[s].push_back(mk(1,{x})); if(sig.find('h')!=string::npos)for(int i=1;i<s-1;i++)for(int x:by[i])for(int y:by[s-1-i])by[s].push_back(mk(2,{x,y}));
    if(sig.find('f')!=string::npos)for(int i=1;i<s;i++)for(int j=1;i+j<s-1;j++)for(int x:by[i])for(int y:by[j])for(int z:by[s-1-i-j])by[s].push_back(mk(3,{x,y,z}));}
  vector<Pat> P; int bad=0,mx=0; for(auto&t:ts){vector<Pat> a;for(int x:t.a)a.push_back(P[x]);P.push_back(gad(t.o,a,gm)); if(!lawful(P.back()))bad++; mx=max(mx,P.back().n);}
  long pr=0,e=0,m1=0,m2=0;string ex; for(size_t i=0;i<ts.size();i++)for(size_t j=0;j<ts.size();j++){pr++;bool a=emb(i,j),b=cov(P[i],P[j]);e+=a; if(a&&!b)m1++; if(!a&&b)m2++;}
  printf("A %-22s size<=%d terms %zu points<=%d not lawful %d pairs %ld embedded %ld | embedded, not covered %ld | covered, not embedded %ld\n",name.c_str(),N,ts.size(),mx,bad,pr,e,m1,m2);fflush(stdout);}
// ---- B: class N2: <=2-height <=1, each point at most K successors in <=2, each such successor maximal in <=1. Trees: node = segments
struct Nd; typedef vector<shared_ptr<Nd>> Fo; struct Nd{vector<Fo> s;}; // s.size()=1+number of successors
static void parse(const Pat&p,int l,int r,Fo&out){ while(l<r){int e=l;while(e+1<r&&p.r1[l][e+1])e++; auto n=make_shared<Nd>(); int c=l+1; for(int j=l+1;j<=e;j++)if(p.r2[l][j]){Fo f;parse(p,c,j,f);n->s.push_back(f);c=j+1;} Fo f;parse(p,c,e+1,f);n->s.push_back(f); out.push_back(n); l=e+1;}}
// ordinals: sums of phi(a,b,x)
struct Ph; typedef vector<shared_ptr<Ph>> Or; struct Ph{Or c[4];};
static int cs(const Or&,const Or&);
static int cp(const Ph&u,const Ph&v){ int j=0,d=0; for(;j<4;j++){d=cs(u.c[j],v.c[j]);if(d)break;} if(!d)return 0; if(d>0)return -cp(v,u); Or V{make_shared<Ph>(v)}; for(int i=j+1;i<4;i++){int e=cs(u.c[i],V); if(e>0)return 1; if(e==0){for(int k=i+1;k<4;k++)if(!u.c[k].empty())return 1;return 0;}} return -1;}
static int cs(const Or&a,const Or&b){for(size_t i=0;;i++){ if(i==a.size())return i==b.size()?0:-1; if(i==b.size())return 1; int d=cp(*a[i],*b[i]); if(d)return d;}}
static Or add(Or a,const Or&b){ if(b.empty())return a; while(!a.empty()&&cp(*a.back(),*b[0])<0)a.pop_back(); a.insert(a.end(),b.begin(),b.end()); return a;}
static Or val(const Fo&f){Or r;for(auto&n:f){ auto p=make_shared<Ph>(); int k=n->s.size(); for(int i=0;i<k;i++)p->c[4-k+i]=val(n->s[i]); if(k>1){Or one{make_shared<Ph>()};p->c[4-k]=add(one,p->c[4-k]);
  Or x=p->c[3]; p->c[3].clear(); Or z{make_shared<Ph>(*p)}; bool cr=0; for(int i=0;i<3;i++)if(!cs(z,p->c[i]))cr=1; p->c[3]=cr?add(one,x):x;}/*shift: the value stands above each place but the last*/ r=add(r,Or{p});} return r;}
// q: forests -> terms over c,g,h,f: empty = c, T F = h(T,F); node: 0 succ g(F); 1 succ f(F1,c,F2); 2 succ f(F1,g(F2),F3)
static int qF(const Fo&f,size_t i); static int qN(const Nd&n){int k=n.s.size(); if(k==1)return mk(1,{qF(n.s[0],0)}); if(k==2)return mk(3,{qF(n.s[0],0),mk(0,{}),qF(n.s[1],0)}); return mk(3,{qF(n.s[0],0),mk(1,{qF(n.s[1],0)}),qF(n.s[2],0)});}
static int qF(const Fo&f,size_t i){return i==f.size()?mk(0,{}):mk(2,{qN(*f[i]),qF(f,i+1)});}
static void partB(int N,int K){ ts.clear();tid.clear();em.clear(); vector<Pat> P; vector<Or> V; vector<int> Q; long all=0;
  for(int n=1;n<=N;n++){ vector<int> re(n); function<void(int)> go=[&](int i){ if(i<0){ Pat p;p.n=n;p.r1.assign(n,vector<char>(n,0));p.r2=p.r1;for(int a=0;a<n;a++){p.r2[a][a]=1;for(int b=a;b<=re[a];b++)p.r1[a][b]=1;}
      vector<pair<int,int>> e;for(int a=0;a<n;a++)for(int b=a+1;b<=re[a];b++)e.push_back({a,b}); for(long m=0;m<(1L<<e.size());m++){Pat z=p;for(size_t t=0;t<e.size();t++)if(m>>t&1)z.r2[e[t].first][e[t].second]=1; if(!lawful(z))continue; all++; bool ok=1; for(int a=0;a<n&&ok;a++){int c=0;for(int b=a+1;b<n;b++)if(z.r2[a][b]){c++; for(int d=b+1;d<n;d++)if(z.r1[b][d])ok=0; } if(c>K)ok=0;} if(!ok)continue;
        P.push_back(z);Fo f;parse(z,0,n,f);V.push_back(val(f));if(K<=2)Q.push_back(qF(f,0));} return;}
      for(int r=i;r<n;r++){bool ok=1;for(int j=i+1;j<=r;j++)if(re[j]>r)ok=0;if(ok){re[i]=r;go(i-1);}} }; go(n-1);}
  long c=0,b1=0,b2=0,eq=0,qe=0,pr=0; for(size_t i=0;i<P.size();i++)for(size_t j=0;j<P.size();j++){pr++;bool k=cov(P[i],P[j]); int d=cs(V[i],V[j]); if(k){c++; if(d>0){b1++; if(b1<=6){for(int t:{(int)i,(int)j}){const Pat&p=P[t];printf("  [%d pts; <=1:",p.n);for(int a=0;a<p.n;a++)for(int b=a+1;b<p.n;b++)if(p.r1[a][b])printf(" %d%d",a,b);printf("; <=2:");for(int a=0;a<p.n;a++)for(int b=a+1;b<p.n;b++)if(p.r2[a][b])printf(" %d%d",a,b);printf("]");}puts("");}} if(d==0&&i!=j)eq++;} if(K<=2&&emb(Q[i],Q[j])){qe++;if(!k)b2++;}}
  printf("B points<=%d successors<=%d all order-2 patterns %ld in the class %zu pairs %ld covered %ld | covered, value falls %ld (same value %ld) | q-terms embedded %ld, of these not covered %ld\n",N,K,all,P.size(),pr,c,b1,eq,qe,b2);fflush(stdout);}
int main(int c,char**v){ int n=c>1?atoi(v[1]):6; partA("gf",0,n+1,"c,g,f; g=ab(s)"); partA("gf",1,n+1,"c,g,f; g=ab(s)b'"); partA("gf",2,n+1,"control: g plain"); partA("ghf",1,n,"c,g,h,f; g=ab(s)b'"); partA("ghf",0,n,"control: g=ab(s), h"); partB(n-1,2); partB(n-1,3);}
