// zfc-iblp: from iblp-trial/scratch/top/xmarks.cpp (lane D), search over ALL diagrams with at most K rows, with E(X,m) for every m and also calls inside S.  ./deep K maxstates
// diagrams alone, reached from D: ./xmarks <cap on rows> <seconds> <seed>; <seed> = 0: all diagrams with at most <cap> rows. Checks (W), (M2), (M3), (M5), (M7), (Rec), (K), (N), (S')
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
struct St{Dg T,X;V phi;int id;};
long long cnt_states=0; map<string,long long> st; map<string,pair<string,int>> ex;
string shD(const Dg&X,int from=3){string s;for(size_t i=from;i<X.size();i++){s+=" "+to_string(X[i].l)+"[";for(int x:X[i].a){s+=to_string(x);if(has(X[i].mk,x))s+="*";s+=",";}s.back()=']';}return s;}
void note(const string&k,const St&s,const string&o=""){long long&c=st[k];c++;auto it=ex.find(k);if(it==ex.end()||(int)s.T.size()<it->second.second){string p;for(int x:s.phi)p+=" "+to_string(x);ex[k]={o+"\n   T"+shD(s.T)+"\n   X"+shD(s.X)+"\n   phi"+p,(int)s.T.size()};}}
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

static string keyof(const St&s){string k;for(auto&r:s.X){k+=char(r.l);k+=char(r.a.size());for(int x:r.a){k+=char(x&255);k+=char(x>>8);}k+=char(r.mk.size());for(int x:r.mk){k+=char(x&255);k+=char(x>>8);}}return k;}
static void nt(const string&k,const Dg&X,const string&o){long long&c=st[k];c++;auto it=ex.find(k);if(it==ex.end()||(int)X.size()<it->second.second)ex[k]={o+"\n   X"+shD(X),(int)X.size()};}
static string S(const V&t){string z;for(int x:t)z+=to_string(x)+" ";return z;}
// E(X,infinity), first K rows (every E(X,m) is a beginning of it); checks (Rec) at every used mark
static bool E1(const Dg&X0,Dg&X){vector<Row>xs;St dummy;dummy.T=X0;dummy.X=X0;X.assign(X0.begin(),X0.end()-1);{Dg Z=X0;size_t n0=X0.size();while((int)Z.size()<=K){vector<Row>w;if(!copyX(Z,w)){nt("copy undefined",X0,"");return false;}Z.pop_back();Z.insert(Z.end(),w.begin(),w.end());}xs.assign(Z.begin()+n0-1,Z.end());}vector<V>book(X.size());
  for(size_t xi=0;xi+1<xs.size()&&(int)X.size()<K;xi++){Row r=xs[xi];int R=X.size()+1;
    for(int b:r.mk){V t;if(!trc(X,r,b,t)){nt("(M2) no trace",X0,"");continue;}int j=t.size()-1;const V&sv=book[t[j-1]-1];if(sv.empty())continue;int q=sv.size();st["used marks, trace "+to_string(j+1)]++;{int rb=book[b-1].size();if(rb<q)nt("|rec b| < q",X0,"");int nx0=r.a[idx(r.a,b)+1];if(nx0!=b+1+rb)nt("used, next not b+1 before",X0,"row "+to_string(R)+" trace "+S(t));}
      for(int i=0;i<=j-2;i++){const V&ri=book[t[i]-1];bool ok=(int)ri.size()==q;for(int h=0;ok&&h<q;h++)ok=ri[h]==t[i+1]+h+1;if(!ok)nt("(Rec) FAILS",X0,"row "+to_string(R)+" trace "+S(t));}
      for(int z:sv)if(idx(r.a,z)>=0)nt("s there before",X0,"");int nx=r.a[idx(r.a,b)+1];if(nx<=b+q)nt("next point too low",X0,"row "+to_string(R)+" trace "+S(t));}
    markc(X,book,r,dummy);V s=chain(X,r);if(s.empty()){X.push_back(r);book.push_back({});}else{vector<Row>f;family(r,R,s,f);X.insert(X.end(),f.begin(),f.end());book.push_back(s);for(size_t j=1;j<f.size();j++)book.push_back({});shift(xs,xi+1,R,s.size());}}
  if((int)X.size()>K)X.resize(K);return true;}
// laws for row n of X as control row; returns the number of long traces with end below the pivot
static int laws(const Dg&X,int n){const Row&C=X[n-1];int p=piv(C),c=0;
  for(int b:C.mk){V t;if(!trc(X,C,b,t)){nt("(M2) no trace",X,"");continue;}int j=t.size()-1;st["marks, trace "+to_string(j+1)]++;{int cc=C.a[idx(C.a,b)+1];if(cc==b+1)st["(K) holds"]++;else{const Row&Z=X[b];string u;if(!has(Z.mk,b))u="row b+1 has no mark b";else{int s0=Z.a[idx(Z.a,b)-Z.l];u=s0==t[j]?"row b+1 has mark b, same source":"row b+1 has mark b, other source";if(s0!=t[j]){bool on=false;for(int e=1;e<j;e++)on|=t[e]==s0;u+=on?" (inner)":" (off trace)";}}nt("(K) fails, "+u,X,"row "+to_string(n)+" mark "+to_string(b)+" next "+to_string(cc)+" trace "+S(t));}}
    if(C.a[idx(C.a,b)-C.l+1]!=lim(X[t[j-1]-1]))nt("(M3) FAILS",X,S(t));
    for(int i=0;i<=j-2;i++){int z=lim(X[t[i]-1]),v=t[i+1];const Row&Z=X[z-1];bool ok=q2(X,z)==v&&has(Z.mk,v);if(ok){int s=Z.a[idx(Z.a,v)-Z.l];ok=false;for(int e=i+2;e<=j;e++)if(t[e]==s)ok=true;}if(!ok)nt("(M5) FAILS",X,"row "+to_string(n)+" trace "+S(t));else st["(M5) ok"]++;}}
  {vector<char>w(n+1,0);int x=n;while(x>0){w[x]=1;x=q2(X,x);}w[0]=1;bool ok=true;for(int y:C.a)if(!w[y])ok=false;if(ok)st["(W) ok"+string(C.mk.empty()?"":", row with marks")]++;else nt("(W) FAILS",X,"row "+to_string(n));
   for(int b:C.mk){V t;if(!trc(X,C,b,t))continue;int cc=C.a[idx(C.a,b)+1];if(cc>=n)continue;int y=cc;while(y>b&&q2(X,y)>b)y=q2(X,y);
     if(y<=b||q2(X,y)!=b){nt("(M7) FAILS, b not on the way of next",X,"row "+to_string(n)+" trace "+S(t));continue;}const Row&Y=X[y-1];if(!has(Y.mk,b)){nt("(M7) FAILS, no mark",X,"row "+to_string(n)+" y "+to_string(y)+" trace "+S(t));continue;}
     int s0=Y.a[idx(Y.a,b)-Y.l];bool on=false;for(size_t e=1;e<t.size();e++)on|=t[e]==s0;if(on)st[s0==t.back()?"(M7) ok, same source":"(M7) ok, inner source"]++;else nt("(M7) FAILS, source",X,"row "+to_string(n)+" y "+to_string(y)+" trace "+S(t));}}
  if(p<1)return 0;V in(n+1,0);in[p]=1;for(int y=p+1;y<=n;y++){in[y]=in[q2(X,y)];if(!in[y])nt("(N) FAILS",X,"y="+to_string(y));}
  for(int r=p;r<=n;r++)for(int b:X[r-1].mk){V t;if(!trc(X,X[r-1],b,t))continue;if(r<n&&b+1==C.a[0]&&b<p){const Row&Q=X[r-1];int cc=Q.a[idx(Q.a,b)+1];if(cc==b+1){string u;if(cc==r)u="next is r";else if(!has(X[b].mk,b))u="no mark b in row b+1";else{int s0=X[b].a[idx(X[b].a,b)-X[b].l];u=s0==t.back()?"same source":"other source";}nt("place b+1=min A_n: "+u,X,"n="+to_string(n)+" r="+to_string(r)+" trace "+S(t));}}int v=t[t.size()-2];if(v>=p)continue;st["end below pivot"]++;int y=-1;for(int x:t)if(x<p){y=x;break;}
      if(y>=C.a[0])st["   and first point below it >= min"]++,c+=t.size()-1;
      if(t.size()>=3){int e=0;while(t[e]>=p)e++;string w="CRITICAL trace "+to_string(t.size())+", points >= pivot "+to_string(e)+(y>=C.a[0]?", y source of n":", y below min");if(st[w]==0)nt(w,X,"n="+to_string(n)+" r="+to_string(r)+" trace "+S(t));else st[w]++;}
      if(lim(X[v-1])>=C.a[0])nt("(S') FAILS",X,"n="+to_string(n)+" r="+to_string(r)+" trace "+S(t));}
  return c;}


// stage 1: all diagrams with <= K1 rows. stage L (3,4,..): every known X is called, the result followed to n+W rows; let k be its first new row with a mark of
// trace length >= L. The cone over the first k rows is searched in full up to k+w rows (all calls at rows > k, all cuts back to k).
struct Set{vector<uint64_t>t;size_t n=0,m;Set(size_t lg):t(size_t(1)<<lg,0),m((size_t(1)<<lg)-1){}bool add(uint64_t h){if(!h)h=1;size_t i=(h*0x9E3779B97F4A7C15ull)>>7&m;while(t[i]){if(t[i]==h)return false;i=(i+1)&m;}t[i]=h;if(++n*4>t.size()*3){vector<uint64_t>o;o.swap(t);t.assign(o.size()*2,0);m=t.size()-1;for(auto x:o)if(x){size_t j=(x*0x9E3779B97F4A7C15ull)>>7&m;while(t[j])j=(j+1)&m;t[j]=x;}}return true;}};
static uint64_t hk(const Dg&X){uint64_t h=1469598103934665603ull;auto f=[&](uint64_t x){h^=x+0x9e3779b97f4a7c15ull+(h<<6)+(h>>2);h*=0xff51afd7ed558ccdull;h^=h>>33;};for(auto&r:X){f(1000+r.l);for(int x:r.a)f(x);f(777);for(int x:r.mk)f(x);f(778);}return h;}
static int tl(const Dg&X,int r){int w=0;V t;for(int b:X[r-1].mk)if(trc(X,X[r-1],b,t))w=max(w,(int)t.size());return w;}
int main(int c,char**v){int K1=atoi(v[1]),W=atoi(v[2]),w=atoi(v[3]),Lmax=atoi(v[4]);size_t cap=atoll(v[5]);setvbuf(stdout,0,_IOLBF,0);
  Dg D={{1,{0,1}},{1,{0,1,2}},{2,{0,1,2,3}},{1,{2,3,4}},{2,{2,3,4,5}},{1,{4,5,6}}};
  Set seen(24);vector<Dg>known,q,next;long long calls=0;
  auto run=[&](Dg X0,int k,size_t lim0,bool keep){ // cone over the first k rows, K set
    size_t n0=seen.n;auto push=[&](Dg X){if((int)X.size()>K)X.resize(K);while((int)X.size()>k){if(!seen.add(hk(X)))return true;laws(X,X.size());q.push_back(X);if(keep)known.push_back(X);X.pop_back();}return true;};
    q.clear();push(X0);while(!q.empty()){if(seen.n-n0>lim0)return false;Dg X=q.back();q.pop_back();if(piv(X.back())<1)continue;Dg Y;calls++;if(E1(X,Y))push(Y);}return true;};
  K=K1;bool full=run(D,0,cap,true);printf("%s with K=%d: %zu diagrams, %lld calls\n",full?"ALL diagrams":"STOPPED",K,seen.n,calls);
  for(int L=3;L<=Lmax;L++){size_t cones=0,cut=0,n0=seen.n;Set done(16);vector<Dg>todo;todo.swap(known);vector<Dg>pass;
    for(auto&X:todo){if(piv(X.back())<1)continue;int n=X.size();K=n+W;Dg Y;if(!E1(X,Y))continue;int k=0;for(int r=n;r<=(int)Y.size();r++)if(tl(Y,r)>=L){k=r;break;}if(!k)continue;
      if(!done.add(hk(Y)))continue;cones++;K=k+w;Dg Z;E1(X,Z);if(!run(Z,k,cap,true))cut++;if(seen.n-n0>20*cap)break;}
    printf("stage %d: %zu entries, %zu cones stopped early, %zu new diagrams\n",L,cones,cut,seen.n-n0);}
  for(auto&x:st)printf("  %s: %lld\n",x.first.c_str(),x.second);for(auto&x:ex)printf("-- %s %s\n",x.first.c_str(),x.second.first.c_str());}
