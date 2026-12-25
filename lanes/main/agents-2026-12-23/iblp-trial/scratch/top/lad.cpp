// guided walks from D: ./lad <cap on rows> <seconds> <seed>; checks (F1), (F2), (Q), (G), the ladder (L1)-(L4), and counts (Ex), (Sep), (Top)
// Exhaustive: all pairs (tape T with <= K rows, diagram X, map phi) reached from D by calls and by cutting last rows.
// A tape longer than K keeps its first K rows until it has been cut to K rows, so it is enough to follow the first K rows.
// Tape and diagram operations written from the definitions (blp.py, iblp.py), completion from the first row to the last on both sides.
#include <bits/stdc++.h>
using namespace std;
typedef vector<int> V;
struct Row{int l; V a; V mk;};            // points without the hidden entry, marks sorted
typedef vector<Row> Dg;                   // row i is D[i-1]
static bool has(const V&v,int x){return binary_search(v.begin(),v.end(),x);}
static int idx(const V&v,int x){auto it=lower_bound(v.begin(),v.end(),x);return it!=v.end()&&*it==x?int(it-v.begin()):-1;}
static int piv(const Row&r){int k=(int)r.a.size()-r.l-1;return k>=0?r.a[k]:0;}
static int lim(const Row&r){return r.a[r.a.size()-r.l];}
static int q2(const Dg&X,int x){const V&a=X[x-1].a;return a.size()>1?a[a.size()-2]:0;}
static char ty(const Row&r){int d=(int)r.a.size()-2*r.l;return d<0?'S':d==0?'M':'L';}
static int fm(const Row&C,int N,int x){int p=piv(C);if(x<C.a[0])return x;if(x>=p)return x+N-p;int i=idx(C.a,x);if(i<0||i+C.l>=(int)C.a.size())return -1;return C.a[i+C.l];}
static bool trc(const Dg&X,const Row&r,int b,V&out){int k=idx(r.a,b)-r.l;if(k<0)return false;out.assign(1,b);while(out.back()>r.a[k])out.push_back(piv(X[out.back()-1]));return out.back()==r.a[k];}
struct St{Dg T,X;V phi;int id;V h;};
long long cnt_states=0; map<string,long long> st; map<string,pair<string,int>> ex;
string shD(const Dg&X,int from=3){string s;for(size_t i=from;i<X.size();i++){s+=" "+to_string(X[i].l)+"[";for(int x:X[i].a){s+=to_string(x);if(has(X[i].mk,x))s+="*";s+=",";}s.back()=']';}return s;}
void note(const string&k,const St&s,const string&o=""){long long&c=st[k];c++;auto it=ex.find(k);if(it==ex.end()||(int)s.T.size()<it->second.second){string p;for(int x:s.phi)p+=" "+to_string(x);ex[k]={o+"\n   T"+shD(s.T)+"\n   X"+shD(s.X)+"\n   phi"+p+"\n   path "+[&]{string z;for(int x:s.h)z+=to_string(x)+" ";return z;}(),(int)s.T.size()};}}
// copied rows of a diagram, all from p to n, appended to rows < n; marks by Def. 10. tape: rows p..lim-1 only, no marks
static bool copyT(const Dg&T,vector<Row>&nw){int n=T.size();const Row&C=T.back();int p=piv(C);if(p<1)return false;int L=lim(C);nw.clear();
  for(int s=p;s<L;s++){Row r;r.l=T[s-1].l;for(int x:T[s-1].a){int y=fm(C,n,x);if(y<0)return false;r.a.push_back(y);}
    // hidden entry s+1 must also be renamed: s+1<=L, fine
    nw.push_back(r);}return true;}
static bool copyX(const Dg&X,vector<Row>&nw){int n=X.size();const Row&C=X.back();int p=piv(C);if(p<1)return false;nw.clear();
  for(int s=p;s<=n;s++){const Row&r=X[s-1];Row w;w.l=r.l;for(int x:r.a){int y=fm(C,n,x);if(y<0)return false;w.a.push_back(y);}
    for(int b:r.mk){if(idx(r.a,b)<0)continue;V t;if(!trc(X,r,b,t))continue;int low=-1;for(int x:t)if(x<p){low=x;break;}bool ok;
      if(low<0||(t.size()>1&&t[t.size()-2]>=p))ok=true;else{int q=idx(r.a,b)-r.l+1;int fv=fm(C,n,low);ok=low<C.a[0]||(fm(C,n,r.a[q])<=C.a[0]&&has(C.mk,fv));}
      if(ok)w.mk.push_back(fm(C,n,b));}
    sort(w.mk.begin(),w.mk.end());nw.push_back(w);}return true;}
static void shift(vector<Row>&src,size_t from,int N,int t){for(size_t i=from;i<src.size();i++){for(int&x:src[i].a)if(x>N)x+=t;for(int&x:src[i].mk)if(x>N)x+=t;}}
// chain of points strictly between pivot and lim on the way of lim, ascending
static V chain(const Dg&D,const Row&r){V s;if((int)r.a.size()>2*r.l||r.l==1)return s;int p=piv(r),u=lim(r);while(true){u=q2(D,u);if(u<=p)break;s.push_back(u);}reverse(s.begin(),s.end());return s;}
static void family(const Row&r,int R,const V&s,vector<Row>&out){int l=r.l,m=r.a.size(),t=s.size();out.clear();bool med=m==2*l;
  for(int i=0;i<=t;i++){Row w;bool last=i==t;V low(r.a.begin(),r.a.begin()+(m-l)),hi(r.a.begin()+(m-l),r.a.end());int c=min(i+1,t);w.a=low;w.a.insert(w.a.end(),s.begin(),s.begin()+c);
    if(!last&&!med)hi.erase(hi.begin());w.a.insert(w.a.end(),hi.begin(),hi.end());for(int j=1;j<=i;j++)w.a.push_back(R+j);
    w.l=last?l+t:(med?l+i+1:l+i);w.mk=r.mk;for(int j=0;j<i;j++)w.mk.push_back(R+j);sort(w.mk.begin(),w.mk.end());w.mk.erase(unique(w.mk.begin(),w.mk.end()),w.mk.end());out.push_back(w);}}
int K; 
static void markc(const Dg&D,const vector<V>&book,Row&r,const St&S){Row o=r;V add,nm;int L=r.l;
  for(int b:o.mk){if(idx(o.a,b)<0)continue;V t;if(!trc(D,o,b,t)||t.size()<2)continue;const V&s=book[t[t.size()-2]-1];if(s.empty())continue;
    bool ok=true;for(size_t j=0;j+2<t.size();j++)if(!has(D[t[j]-1].a,t[j+1]+1))ok=false; if(!ok){note("condition (3) fails",S);continue;}
    st["marks used, trace "+to_string(t.size())]++;
    add.insert(add.end(),s.begin(),s.end());for(int i=1;i<=(int)s.size();i++)nm.push_back(b+i);L+=s.size();}
  if(add.empty())return;set<int>A(r.a.begin(),r.a.end());size_t n0=A.size();A.insert(add.begin(),add.end());A.insert(nm.begin(),nm.end());if(A.size()!=n0+add.size()+nm.size())note("mark completion: point already there",S);
  r.a.assign(A.begin(),A.end());set<int>M(r.mk.begin(),r.mk.end());M.insert(nm.begin(),nm.end());r.mk.assign(M.begin(),M.end());r.l=L;}
static bool isPre(const V&a,int x,int y,int z){return a.size()>=3&&a[0]==x&&a[1]==y&&a[2]==z;}
// kinds with the hidden entry: limit (0,1,2,a,n|n+1)/3; successor (0,1,2,n|n+1)/2
enum{ZERO,DEL,SUCC,LIMIT,RM};
static int cas(const Dg&T,vector<Row>&nw){if(T.size()<=2)return ZERO;if(!copyT(T,nw))return DEL;const Row&r=T.back();
  if(r.a.size()==4&&isPre(r.a,0,1,2))return SUCC;if(r.a.size()==5&&r.l==3&&isPre(r.a,0,1,2))return LIMIT;return RM;}
static string keyof(const St&s){string k;auto put=[&](const Dg&D){for(auto&r:D){k+=char(r.l);k+=char(r.a.size());for(int x:r.a){k+=char(x&255);k+=char(x>>8);}k+=char(r.mk.size());for(int x:r.mk){k+=char(x&255);k+=char(x>>8);}}k+='|';};put(s.T);put(s.X);for(int x:s.phi){k+=char(x&255);k+=char(x>>8);}return k;}
static string keyT(const Dg&D){string k;for(auto&r:D){k+=char(r.l);k+=char(r.a.size());for(int x:r.a)k+=char(x);}return k;}
bool TO=false; // tapes only
// phi: phi[r] for r=0..n
static bool call(const St&S,St&R){vector<Row>nw;int c=cas(S.T,nw);if(c==ZERO||c==DEL||c==SUCC)return false;int n=S.T.size();const Row&C=S.T.back();int a=piv(C);
  R.T.assign(S.T.begin(),S.T.end()-1);R.phi.assign(S.phi.begin(),S.phi.end()-1);R.X.clear();
  if(c==LIMIT){int A=C.a[3];Row h;h.l=1;h.a={A,n};Dg Y=S.T;Y.back()=h;int d=n-A; // blocks
    R.T.assign(Y.begin(),Y.end()-1);for(int i=n;i<=K;i++){Row r=R.T[i-d-1];for(int&x:r.a)if(x>=A)x+=d;R.T.push_back(r);}
    if(TO)return true;
    int N=S.phi[n],fa=S.phi[A];vector<Row>x1;if(!copyX(S.X,x1)){note("X copy undefined",S);return false;}
    if(x1.empty()||x1[0].l!=1||x1[0].a!=V({fa,N})){note("limit row",S);return false;}
    Dg Z(S.X.begin(),S.X.end()-1);Z.push_back(x1[0]);R.phi=S.phi;R.phi.pop_back();int dd=N-fa;for(int i=n;i<=K;i++)R.phi.push_back(R.phi[i-d]+dd);
    int need=R.phi[K];while((int)Z.size()-1<need){vector<Row>w;if(!copyX(Z,w)){note("X copy undefined",S);return false;}Z.pop_back();Z.insert(Z.end(),w.begin(),w.end());}
    Z.resize(need);R.X=Z;return true;}
  // rule 5
  int N=S.phi[n];vector<Row>xs;vector<V>book;size_t xi=0;Dg&X=R.X;if(!TO){if(!copyX(S.X,xs)){note("X copy undefined",S);return false;}X.assign(S.X.begin(),S.X.end()-1);book.assign(X.size(),V());}
  // partner of new tape row j (0-based) is xs[ phi(a+j)-phi(a) ]
  int fa=S.phi[a];auto stepX=[&](V&s,int&Rr){ // process next X row; returns record and row number
    Row r=xs[xi];Rr=X.size()+1;markc(X,book,r,S);s=chain(X,r);if(s.empty()){X.push_back(r);book.push_back({});}else{vector<Row>f;family(r,Rr,s,f);X.insert(X.end(),f.begin(),f.end());book.push_back(s);for(size_t j=1;j<f.size();j++)book.push_back({});shift(xs,xi+1,Rr,s.size());}xi++;};
  for(size_t j=0;j<nw.size()&&(int)R.T.size()<K;j++){Row r=nw[j];int Rt=R.T.size()+1;V s=ty(r)=='M'?chain(R.T,r):V();
    V sx;int Rx=0;if(!TO){size_t want=S.phi[a+j]-fa;while(xi<want){V d;int e;stepX(d,e);}stepX(sx,Rx);}
    if(s.empty()){R.T.push_back(r);R.phi.push_back(Rx);if(!TO&&ty(r)!='S'&&!sx.empty()){note(string("X completes a row that T has as ")+ty(r),S);}}
    else{vector<Row>f;family(r,Rt,s,f);for(auto&w:f){w.mk.clear();R.T.push_back(w);}shift(nw,j+1,Rt,s.size());R.phi.push_back(Rx);
      if(!TO){int r0=a+j;const Row&o=S.T[r0-1];int p0=piv(o),l0=lim(o);
        bool src=p0>=C.a[0];bool old=l0<a;string cl=old?(src?"source pair":"lim = min"):"lim >= pivot";st["T completes, "+cl]++;
        if(old&&src&&st["T completes, source pair"]==1)note("example: T completes, source pair",S,"r0="+to_string(r0));
        // R*: medium row of the block of r0 with lim = phi(lim r0)
        int Rs=0;for(int y=S.phi[r0];y<S.phi[r0+1];y++)if(ty(S.X[y-1])=='M'&&lim(S.X[y-1])==S.phi[l0])Rs=y;
        if(!Rs)note("no R*",S,"r0="+to_string(r0));else{const Row&w=S.X[Rs-1];int us=0;(void)us;if(piv(w)!=S.phi[p0]){st["R* with extra pivot, "+cl]++;note("example: R* with extra pivot, "+cl,S,"r0="+to_string(r0));}
          int pv=fm(S.X.back(),N,piv(w));if(pv>=R.phi[s[0]])note("(G+) FAILS",S,"r0="+to_string(r0));}
        bool top=true;for(int u:s)if(idx(sx,R.phi[u])<0)top=false;
        if(top){for(int u:s)R.phi.push_back(Rx+idx(sx,R.phi[u])+1);if(sx.size()!=s.size())st["record of X longer than that of T"]++;}
        else note("(Top) fails",S,"r0="+to_string(r0));
        // whole block of r0, then the members with pivot phi(s_j)
        {V d;int e;while(xi<(size_t)(S.phi[r0+1]-fa)&&xi<xs.size())stepX(d,e);}
        V old_(R.phi.end()-(top?s.size():0),R.phi.end());if(top)R.phi.resize(R.phi.size()-s.size());V w2;
        for(int u:s){int v=R.phi[u],hit=0,c2=0;for(int y=Rx+1;y<=(int)X.size();y++)if(piv(X[y-1])==v){hit=y;c2++;}if(c2!=1){note("LADDER FAILS: partner",S,"r0="+to_string(r0));return false;}w2.push_back(hit);}
        if(top&&w2!=old_)note("ladder partner differs from the first family",S);
        {int f1=0;for(int y:w2){int g=0;for(size_t i=0;i<w2.size();i++);(void)g;(void)y;}(void)f1;}
        for(int y:w2)R.phi.push_back(y);}
      else for(size_t i=0;i<s.size();i++)R.phi.push_back(0);
      st["T completes"]++;}}
  if((int)R.T.size()>K){R.T.resize(K);}R.phi.resize(R.T.size()+1);if(!TO)X.resize(R.phi.back());return true;}
static void check(const St&S){ // last row of T
  int n=S.T.size();const Row&r=S.T[n-1];int m=r.a.size(),l=r.l;
  if(!TO){const Row&w=S.X[S.phi[n]-1];const V&ph=S.phi;if(w.a[0]!=ph[r.a[0]])note("F1",S);for(int k=0;k+l<m;k++){int i=idx(w.a,ph[r.a[k]]),j=idx(w.a,ph[r.a[k+l]]);if(i<0||j!=i+w.l)note("F2",S);}
    int z=ph[q2(S.T,n)],x=S.phi[n];while(x>z)x=q2(S.X,x);if(x!=z)note("Q",S);
    if(ty(r)!='S'){bool e=w.l==l&&(int)w.a.size()==m;for(int k=0;e&&k<m;k++)e=w.a[k]==ph[r.a[k]];if(!e)note(string("(Ex) fails ")+ty(r),S);else st["(Ex) ok"]++;}else if((int)w.a.size()!=m)st["short rows with extra points"]++;}
  if(!TO&&n>4){int r1=n-1;const Row&o=S.T[r1-1];if(ty(o)=='M'&&o.l>1){bool g=false;for(int y=S.phi[r1];y<S.phi[n]&&!g;y++){const Row&w=S.X[y-1];if(ty(w)!='M'||lim(w)!=S.phi[lim(o)]||w.a[0]!=S.phi[o.a[0]])continue;g=true;int M1=o.a.size();for(int k=0;k+o.l<M1;k++){int i=idx(w.a,S.phi[o.a[k]]),j=idx(w.a,S.phi[o.a[k+o.l]]);if(i<0||j!=i+w.l)g=false;}}if(!g)note("(G) fails",S);else st["(G) ok"]++;}}
  if(!TO&&n>4){int r1=n-1;const Row&o=S.T[r1-1];if(ty(o)=='M'&&o.l>1){const V&ph=S.phi;V Rg;for(int y=ph[r1];y<ph[n];y++)Rg.push_back(y);int u=Rg.size()-1;string bad;auto X=[&](int i)->const Row&{return S.X[Rg[i]-1];};
     if(piv(X(0))!=ph[piv(o)])bad+="L1a ";for(int i=0;i<=u;i++){const Row&w=X(i);if(lim(w)!=(i<u?piv(X(i+1)):ph[lim(o)]))bad+="L1b ";if(w.a[0]!=ph[o.a[0]])bad+="L2a ";
       auto pr=[&](int x,int y){int p1=idx(w.a,x),p2=idx(w.a,y);return p1>=0&&p2==p1+w.l;};for(int k=0;k+o.l+1<(int)o.a.size();k++)if(!pr(ph[o.a[k]],ph[o.a[k+o.l]]))bad+="L2b ";for(int g=0;g<=i;g++)if(!pr(piv(X(g)),Rg[g]))bad+="L2c ";
       for(int g=0;g<i;g++)if(!has(w.mk,Rg[g]))bad+="L3 ";if(ty(w)!=(i<u?'S':'M'))bad+="L4 ";}
     if(bad.size())note("LADDER FAILS",S,bad);else st[u?"ladder ok, more than one step":"ladder ok, one step"]++;if(u>0)st["ladder length max"]=max(st["ladder length max"],(long long)u+1);}}
  // (Sep) with n as control row
  if(m>l){int a=piv(r),L=lim(r),c=r.a[0];if(a>=1)for(int y1=max(a,4);y1<L;y1++){const Row&z=S.T[y1-1];if(ty(z)=='S'||z.l<2)continue;for(int y:z.a){if(y<max(a,4)||y==y1||ty(S.T[y-1])!='S')continue;int p=piv(S.T[y-1]),Li=lim(S.T[y-1]);if(p<c&&c<=Li)note("(Sep) fails",S,"y1="+to_string(y1)+" y="+to_string(y));else st["(Sep) ok"]++;}}}
}

static St cutTo(St s,int k){if((int)s.T.size()>k){if(!s.h.empty()&&s.h.back()<0)s.h.back()=-k;else if(!s.h.empty()&&s.h.back()>k&&false)s.h.back()=k;else s.h.push_back(-k);}s.T.resize(k);s.phi.resize(k+1);s.X.resize(s.phi[k]);return s;}
static int score(const St&s){ // medium rows (step>=2) with an extra point between pivot and lim
  int c=0,n=s.T.size();for(int r=4;r<=n;r++){const Row&o=s.T[r-1];if(ty(o)!='M'||o.l<2)continue;const Row&w=s.X[s.phi[r]-1];if(lim(w)!=s.phi[lim(o)]){c+=r<n?3:1;}}return c;}
// guided walks: argv: cap on rows, seconds, seed
int main(int c,char**v){K=atoi(v[1]);double sec=atof(v[2]);mt19937_64 g(atoi(v[3]));St D;D.T={{1,{0,1}},{1,{0,1,2}},{2,{0,1,2,3}},{1,{2,3,4}},{2,{2,3,4,5}},{1,{4,5,6}}};D.X=D.T;for(int i=0;i<=6;i++)D.phi.push_back(i);
  vector<St> pool[4];pool[0].push_back(D);auto t0=chrono::steady_clock::now();long long calls=0;auto R=[&](int n){return int(g()%n);};size_t PM=4000;
  auto cls=[&](const St&s){int x=score(s);return x==0?0:x<3?1:x<6?2:3;};
  auto add=[&](const St&s){int k=cls(s);auto&p=pool[k];if(p.size()<PM)p.push_back(s);else p[R(PM)]=s;st["pool class "+to_string(k)]++;};
  while(chrono::duration<double>(chrono::steady_clock::now()-t0).count()<sec){int k=R(4);while(pool[k].empty())k=R(4);St s=pool[k][R(pool[k].size())];int kk=k;
    for(int step=0;step<60;step++){int n=s.T.size();if(n<4)break;
      int u=R(10);if(u<3&&n>7){int d=1+R(R(3)?3:n/2);if(n-d>=6)s=cutTo(s,n-d);else continue;}
      else{vector<Row>nw;int cc=cas(s.T,nw);if(cc==ZERO)break;if(cc==DEL||cc==SUCC){s=cutTo(s,n-1);continue;}
        St r;if(!call(s,r))break;calls++;r.h=s.h;r.h.push_back(r.T.size());if(s.T.size()<(size_t)K&&(int)r.T.size()==K&&R(2)){int m=n-1+R(K-n+1)+1;if(m<K)r=cutTo(r,m);}
        for(int y=n;y<=(int)r.T.size();y++)check(cutTo(r,y));s=r;}
      int x=cls(s);if(x>0||R(40)==0)add(s);if(x<kk&&R(4))break;kk=x;}}
  printf("cap %d calls %lld\n",K,calls);for(auto&x:st)printf("  %s: %lld\n",x.first.c_str(),x.second);for(auto&x:ex)printf("-- %s %s\n",x.first.c_str(),x.second.first.c_str());}
