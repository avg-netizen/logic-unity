// coll.cpp U LINKS KMAX M1 M2 [CTL [T]] : all pairs of different readings with at most U units and LINKS links, levels <= KMAX;
// for every number m of base rows in M1..M2: is there ANY base T (a function j -> m rows, no condition on the rows) that gives both the same rows?
// The rows T(j)[i] are unknowns. All maps on entries are strictly increasing, so an equation with a known side has one solution or none;
// equations between unknowns only are solved by the row (0;1), which every map fixes. So the answer is exact for every pair.
// CTL 10: the real rules, only tapes with at most 51 + 2m rows after the stem. With U=2, LINKS=8, KMAX >= (27+m)/6 this contains ALL readings of tapes
// with at most 46 + 2m rows: 3 units give at least 47 + 3m rows, a link needs a kid and n links give at least 38 + 2m + n, level k at least 19 + m + 6k (least.py).
// CTL 0: the real rules. CTL 1: rel keeps 3; CTL 2: kids are not shifted; CTL 3: the block of a seed is the base alone, not shifted (here T(j) can imitate a link).
#include <bits/stdc++.h>
using namespace std; typedef vector<pair<int,int>> Map; // (start, shift), first start 0
static int CTL=0;
int ap(const Map&f,int x){int s=0;for(auto&p:f){if(p.first<=x)s=p.second;else break;}return x+s;}
Map comp(const Map&g,const Map&f){ // g after f
  set<int> b;for(auto&p:f)b.insert(p.first);
  for(size_t i=0;i<f.size();i++){int lo=f[i].first,hi=i+1<f.size()?f[i+1].first:INT_MAX;for(auto&q:g){int x=q.first-f[i].second;if(x>=lo&&x<hi)b.insert(x);}}
  Map r;for(int x:b){int s=ap(g,ap(f,x))-x;if(r.empty()||r.back().second!=s)r.push_back({x,s});}return r;}
bool inv(const Map&f,int y,int&x){for(size_t i=0;i<f.size();i++){int hi=i+1<f.size()?f[i+1].first:INT_MAX;x=y-f[i].second;if(x>=f[i].first&&x<hi)return true;}return false;}
Map mup(int o,int W){if(!W)return{{0,0}};return{{0,0},{o,W}};}
Map mrel(int c,int n){Map r{{0,0}};int a=CTL==1?0:min(c,n);if(a)r.push_back({3,a});if(r.back().second!=n)r.push_back({4,n});return r;}
struct Row{bool c;vector<int>e;int j,i;Map f;};
typedef vector<Row> Tape; typedef vector<int> V;
Row K(V e,int s){e.push_back(-s-1);return{true,e,0,0,{}};} // last member: second component, coded negative
Row act(const Map&f,const Row&r){Row q=r;if(r.c){for(auto&x:q.e)if(x>=0)x=ap(f,x);}else q.f=comp(f,r.f);return q;}
Tape act(const Map&f,const Tape&t){Tape r;r.reserve(t.size());for(auto&x:t)r.push_back(act(f,x));return r;}
void add(Tape&a,const Tape&b){a.insert(a.end(),b.begin(),b.end());}
int mon(int a,int b){return max(a-b,0);}
int m; Row node(int j,int k){return K({0,1,2,j,k,k+1},3);}
Tape Bl(const Tape&P,int j,int k){Tape r{K({3,4,j,k,k+1},2),node(j,k+1),K({3,4,j,k,k+2,k+3},3),node(j,k+3)};add(r,act(mrel(mon(k,1),k),P));return r;}
Tape Tk(int k,int j){if(!k){Tape r;for(int i=0;i<m;i++)r.push_back({false,{},j,i,{{0,0}}});return r;}
  Tape a=Tk(k-1,j);int g=j+a.size();add(a,Bl({},j,g));a.push_back(K({3,4,j,g+2,g+4,g+5},3));a.push_back(node(j,g+5));return a;}
Tape dbl(const Tape&V_,int j,const Tape&X){Tape r=X;add(r,act(mrel(mon(j,3),mon(j,4)+X.size()),V_));return r;}
Tape L(int k,const Tape&P,const Tape&Q,int j){Tape t=Tk(k,j);int g=j+t.size();add(t,dbl(Q,g,Bl(P,j,g)));return t;}
Tape F(){return{K({0,1,2,3,4,5},3),K({3,4,5,6},1),K({3,4,5,6,7},2),K({5,6,7,8},1),K({0,1,2,6,8,9},3)};}
// readings: seed (id 0) or (k,P,Q,events); event >= 0: kid with that id; event < 0: link to block number -1-event
struct T_{int k,P,Q;vector<int>ev;int u,l;}; vector<T_> A;
long lenof(int t,vector<long>&M){if(t==0)return 5;if(M[t])return M[t];auto&a=A[t];long p=lenof(a.P,M),q=lenof(a.Q,M),l=m+6*a.k+4+p+q,r=p+l;for(int e:a.ev)r+=e<0?1:(e==0&&CTL==3?m+6*a.k:l+lenof(e,M));return M[t]=r;}
Tape rows(int t){if(t==0)return F();auto a=A[t];Tape P=rows(a.P),Q=rows(a.Q);int j=P.size()+4;Tape U=P;add(U,L(a.k,P,Q,j));int o=U.size()+4;Tape l=L(a.k,P,Q,o);vector<int>ls;
  for(int e:a.ev){int W=0;for(int x:ls)W+=x;Tape b;if(e==0&&CTL==3)b=Tk(a.k,o);else if(e>=0)b=act(mup(o,CTL==2?0:W),dbl(rows(e),o,l));else{int s=0;for(int i=0;i<-1-e;i++)s+=ls[i];b={node(o+s,o+W)};}add(U,b);ls.push_back(b.size());}return U;}
string show(int t){if(!t)return"s";auto&a=A[t];string r="("+to_string(a.k)+" "+show(a.P)+" "+show(a.Q)+" [";for(int e:a.ev)r+=(e<0?"#"+to_string(-1-e):show(e))+" ";return r+"])";}
void gen(int U,int Lk,int Km){ // all readings by units (moves and blocks that are kids); the level of a part is at least the level of the whole
  A.push_back({99,0,0,{},0,0});
  for(int u=1;u<=U;u++){int N=A.size();
    for(int k=0;k<=Km;k++)for(int P=0;P<N;P++)if(A[P].k>=k)for(int Q=0;Q<N;Q++)if(A[Q].k>=k){int r=u-1-A[P].u-A[Q].u,l=Lk-A[P].l-A[Q].l;if(r<0||l<0)continue;
      vector<int>ev;function<void(int,int)>go=[&](int r,int l){if(!r)A.push_back({k,P,Q,ev,u,Lk-l});
        if(r)for(int x=0;x<N;x++)if(A[x].k>=k&&A[x].u+1<=r&&A[x].l<=l){ev.push_back(x);go(r-1-A[x].u,l-A[x].l);ev.pop_back();}
        if(l)for(int i=0;i<(int)ev.size();i++){ev.push_back(-1-i);go(r,l-1);ev.pop_back();}};
      go(r,l);}}}
bool unify(const Tape&a,const Tape&b,map<pair<int,int>,V>&S){
  int n=a.size();vector<int>E;S.clear();
  auto put=[&](const Row&r,const V&c){V x;for(int y:c){if(y<0){x.push_back(y);continue;}int z;if(!inv(r.f,y,z))return false;x.push_back(z);}auto k=make_pair(r.j,r.i);auto it=S.find(k);if(it==S.end()){S[k]=x;return true;}return it->second==x;};
  for(int i=n-1;i>=0;i--)if(a[i].c&&b[i].c&&a[i].e!=b[i].e)return false;
  for(int i=n-1;i>=0;i--){if(a[i].c&&b[i].c)continue;if(b[i].c){if(!put(a[i],b[i].e))return false;}else if(a[i].c){if(!put(b[i],a[i].e))return false;}else if(a[i].j!=b[i].j||a[i].i!=b[i].i||a[i].f!=b[i].f)E.push_back(i);}
  for(bool ch=true;ch;){ch=false;for(int i:E){auto p=S.find({a[i].j,a[i].i}),q=S.find({b[i].j,b[i].i});bool kp=p!=S.end(),kq=q!=S.end();if(!kp&&!kq)continue;
      size_t s=S.size();V c;if(kp){for(int x:p->second)c.push_back(x<0?x:ap(a[i].f,x));if(!put(b[i],c))return false;}else{for(int x:q->second)c.push_back(x<0?x:ap(b[i].f,x));if(!put(a[i],c))return false;}
      if(S.size()!=s)ch=true;}}
  return true;}
int main(int c,char**v){int U=atoi(v[1]),Lk=atoi(v[2]),Km=atoi(v[3]),m1=atoi(v[4]),m2=atoi(v[5]);if(c>6)CTL=atoi(v[6]);
  gen(U,Lk,Km);printf("units<=%d links<=%d levels<=%d: %zu readings\n",U,Lk,Km,A.size());
  if(c>7){m=m1;for(int t=0;t<(int)A.size();t+=atoi(v[7])){printf("= %s\n",show(t).c_str());for(auto&r:rows(t)){if(r.c)for(int x:r.e)printf("%d ",x);else{printf("T %d %d :",r.j,r.i);for(auto&p:r.f)printf(" %d+%d",p.first,p.second);}puts("");}}return 0;}
  long tot=0,hit=0,big=0;
  for(m=m1;m<=m2;m++){vector<long>M(A.size(),0);map<long,vector<int>>G;for(size_t t=0;t<A.size();t++)if(CTL!=10||lenof(t,M)<=51+2*m)G[lenof(t,M)].push_back(t);
    long pr=0,h=0;for(auto&g:G){if(g.second.size()<2)continue;vector<Tape>R;for(int t:g.second){R.push_back(rows(t));if((long)R.back().size()!=g.first){puts("length wrong");return 1;}}big=max(big,g.first);
      map<pair<int,int>,V>S;for(size_t x=0;x<R.size();x++)for(size_t y=0;y<x;y++){pr++;if(unify(R[x],R[y],S)){h++;if(hit+h<=3){printf("COLLISION m=%d rows=%ld\n  %s\n  %s\n",m,g.first,show(g.second[x]).c_str(),show(g.second[y]).c_str());for(auto&s:S){printf("  T(%d)[%d] =",s.first.first,s.first.second);for(int e:s.second)printf(" %d",e);puts("");}}}}}
    tot+=pr;hit+=h;if(m<=3||m%10==0)printf("m=%d: pairs of equal length %ld, collisions %ld\n",m,pr,h);fflush(stdout);}
  printf("all: %ld pairs, longest compared %ld rows, collisions %ld\n",tot,big,hit);}
