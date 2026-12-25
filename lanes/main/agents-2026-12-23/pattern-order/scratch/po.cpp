// nf.cpp N K L : all patterns of order N with at most K points; edges "e(Q) <= e(P)" by sound rules only; then: is each pattern with at most L points
// equivalent to exactly one standard matrix?   Rules (P has a covering with top g => Q has one with top <= g):
//  D: Q is P without one point.  W: same points, fewer relations.
//  R: a <=_n b in P, Y a nonempty subset of [a,b): copy Y' directly below a; X -> Y' as X -> Y; inside Y' as Y; y' <=_m a iff y <=_m b, m < n.
//  U: a <=_n b, n >= 2, Y a nonempty subset of [a,b): copy Y'' directly below b; from points below a and inside as Y; y'' <=_m b iff y <=_m b, m <= n-2.
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
int N,K,L,RU=1; struct P{int n; u64 r[4];}; // r[m] bit i*8+j : i<j and i <=_{m+1} j
inline bool rl(const P&p,int m,int i,int j){ return i==j || (i<j && (m<0 || (p.r[m]>>(i*8+j)&1))); }
inline void st(P&p,int m,int i,int j){ if(i<j) p.r[m]|=1ull<<(i*8+j); }
struct H{ size_t operator()(const P&p)const{ u64 h=p.n; for(int m=0;m<N;m++) h=(h^p.r[m])*0x9E3779B97F4A7C15ull,h^=h>>29; return h; } }; struct Eq{ bool operator()(const P&a,const P&b)const{ if(a.n!=b.n) return false; for(int m=0;m<N;m++) if(a.r[m]!=b.r[m]) return false; return true; } };
bool isPat(const P&p){ for(int m=0;m<N;m++) for(int x=0;x<p.n;x++) for(int y=x+1;y<p.n;y++){ if(rl(p,m,x,y)&&!rl(p,m-1,x,y)) return false; for(int z=y+1;z<p.n;z++){ if(rl(p,m,x,y)&&rl(p,m,y,z)&&!rl(p,m,x,z)) return false; if(rl(p,m-1,y,z)&&rl(p,m,x,z)&&!rl(p,m,x,y)) return false; } } return true; }
// least pattern containing the given relations (all three laws are Horn)
void close(P&p){ bool ch=true; while(ch){ ch=false; for(int m=0;m<N;m++) for(int x=0;x<p.n;x++) for(int y=x+1;y<p.n;y++){ if(m&&rl(p,m,x,y)&&!rl(p,m-1,x,y)){st(p,m-1,x,y);ch=true;} for(int z=y+1;z<p.n;z++){ if(rl(p,m,x,y)&&rl(p,m,y,z)&&!rl(p,m,x,z)){st(p,m,x,z);ch=true;} if(rl(p,m-1,y,z)&&rl(p,m,x,z)&&!rl(p,m,x,y)){st(p,m,x,y);ch=true;} } } } }
typedef vector<int> Col; typedef vector<Col> Mat;
Mat mat(const P&p){ Mat A(p.n,Col(N,0)); for(int m=0;m<N;m++) for(int j=0;j<p.n;j++) for(int i=0;i<j;i++) A[j][m]+=rl(p,m,i,j); return A; }
string s(const Mat&A){ string t; for(auto&c:A){ t+="("; for(int m=0;m<N;m++){ if(m) t+=","; t+=to_string(c[m]); } t+=")"; } return t.empty()?"-":t; }
int parent(const Mat&A,int m,int i,vector<vector<int>>&Q){ for(int j=i-1;j>=0;j--) if(A[j][m]<A[i][m]){ if(m==0) return j; int a=Q[m-1][i]; while(a>j) a=Q[m-1][a]; if(a==j) return j; } return -1; }
vector<vector<int>> parents(const Mat&A){ vector<vector<int>> Q(N,vector<int>(A.size(),-1)); for(int m=0;m<N;m++) for(size_t i=0;i<A.size();i++) Q[m][i]=parent(A,m,i,Q); return Q; }
Mat expand(const Mat&A,int n){ auto Q=parents(A); int c=A.size()-1,m0=-1; for(int m=0;m<N;m++) if(Q[m][c]>=0) m0=m; Mat B(A.begin(),A.end()-1); if(m0<0) return B; int r=Q[m0][c]; auto anc=[&](int m,int i,int j){ while(j>i) j=Q[m][j]; return j==i; };
  for(int i=1;i<=n;i++) for(int d=r;d<c;d++){ Col D=A[d]; for(int m=0;m<m0;m++) if(anc(m,r,d)) D[m]+=i*(A[c][m]-A[r][m]); B.push_back(D);} return B; }
bool standard(const Mat&A){ if(A.empty()) return true; Mat S; for(int i=0;i<=(int)A.size();i++) S.push_back(Col(N,i)); if(S<A) return false; while(S!=A){ if(S<A) return false; int n=0; Mat T=expand(S,0); while(T<A){ if(T.size()>=A.size()) return false; n++; Mat U=expand(S,n); if(U==T) return false; T=U; } S=T; } return true; }
int main(int ac,char**av){ N=atoi(av[1]);K=atoi(av[2]);L=atoi(av[3]); if(ac>4) RU=atoi(av[4]);
  vector<P> V; vector<size_t> at(K+2,0); { vector<P> cur; P e; memset(&e,0,sizeof e); e.n=1; cur.push_back(e); for(int n=1;n<=K;n++){ at[n]=V.size(); V.insert(V.end(),cur.begin(),cur.end()); vector<P> nx; if(n<K) for(auto&p:cur){ function<void(P,int)> g=[&](P q,int m){ if(m==N){ nx.push_back(q); return; } g(q,m+1); int j=n; // choose the m-parent among eligible
            for(int i=j-1;i>=0;i--) if(rl(q,m-1,i,j)){ bool ok=true; for(int x=i+1;x<j&&ok;x++) if(rl(q,m-1,x,j)&&!rl(q,m,i,x)) ok=false; if(!ok) continue; P t=q; st(t,m,i,j); for(int x=0;x<i;x++) if(rl(q,m,x,i)) st(t,m,x,j); g(t,m+1); } };
          P q=p; q.n=n+1; g(q,0); } cur=nx; } at[K+1]=V.size(); }
  unordered_map<P,int,H,Eq> id; for(size_t i=0;i<V.size();i++){ if(!isPat(V[i])){puts("not a pattern");return 1;} id[V[i]]=i; } int M=V.size(); if((int)id.size()!=M){ puts("double"); return 1; }
  vector<char> sd(M); vector<Mat> A(M); long ns=0; for(int i=0;i<M;i++){ A[i]=mat(V[i]); sd[i]=standard(A[i]); ns+=sd[i]; } printf("N %d K %d: patterns %d, standard %ld\n",N,K,M,ns); fflush(stdout);
  vector<vector<int>> E(M); long ne=0; auto sub=[&](const P&p,unsigned mask){ P q; memset(&q,0,sizeof q); vector<int> v; for(int i=0;i<p.n;i++) if(mask>>i&1) v.push_back(i); q.n=v.size(); for(int m=0;m<N;m++) for(int i=0;i<q.n;i++) for(int j=i+1;j<q.n;j++) if(rl(p,m,v[i],v[j])) st(q,m,i,j); return q; };
  auto add=[&](int i,const P&q){ auto it=id.find(q); if(it==id.end()){ printf("result is no pattern: from %s\n",s(A[i]).c_str()); exit(1);} if(it->second!=i) E[i].push_back(it->second); };
  for(int i=0;i<M;i++){ const P&p=V[i]; int n=p.n; if(n>1) for(int x=0;x<n;x++) add(i,sub(p,((1u<<n)-1)&~(1u<<x)));
    for(int a=0;a<n;a++) for(int b=a+1;b<n;b++) if(rl(p,0,a,b)){ int k=0; while(k<N&&rl(p,k,a,b)) k++; int w=b-a; for(unsigned Y=1;Y<(1u<<w);Y++){ int c=__builtin_popcount(Y); if(n+c>K) continue; vector<int> y; for(int t=0;t<w;t++) if(Y>>t&1) y.push_back(a+t);
          auto mk=[&](int at0,int h,int mx){ auto f=[&](int x){ return x<at0?x:x+c; }; P q; memset(&q,0,sizeof q); q.n=n+c; for(int m=0;m<N;m++){ for(int u=0;u<n;u++) for(int v=u+1;v<n;v++) if(rl(p,m,u,v)) st(q,m,f(u),f(v)); for(int u=0;u<c;u++){ for(int v=u+1;v<c;v++) if(rl(p,m,y[u],y[v])) st(q,m,at0+u,at0+v); for(int x=0;x<a;x++) if(rl(p,m,x,y[u])) st(q,m,x,at0+u); if(m+1<=mx&&rl(p,m,y[u],b)) st(q,m,at0+u,at0+c); } if(RU>=3&&h>=3&&m+1<=h-1) for(int u=0;u<c;u++) if(rl(p,m,a,y[u])) for(int x=0;x<at0;x++) if(rl(p,m,x,at0)) st(q,m,x,at0+u); } close(q); add(i,q); };
          mk(a,0,k-1); // R
          if(RU) for(int d=a+1;d<n;d++){ int h=0; while(h<N&&rl(p,h,a,d)) h++; if(h<2||(RU==1&&d!=b)) continue; mk(d,h,min(k-1,h-2)); } // T: transfer to the target d of a <=_h d
        } }
  }
  for(int n=1;n<=K;n++) for(size_t i=at[n];i<at[n+1];i++){ vector<int> w; for(size_t j=at[n];j<at[n+1];j++) if(j!=i){ bool ok=true; for(int m=0;m<N;m++) if(V[j].r[m]&~V[i].r[m]){ok=false;break;} if(ok) w.push_back(j); } auto pc=[&](int j){ int c=0; for(int m=0;m<N;m++) c+=__builtin_popcountll(V[j].r[m]); return c; }; sort(w.begin(),w.end(),[&](int x,int y){return pc(x)>pc(y);}); vector<int> kp; for(int j:w){ bool c=false; for(int k:kp){ bool ok=true; for(int m=0;m<N;m++) if(V[j].r[m]&~V[k].r[m]){ok=false;break;} if(ok){c=true;break;} } if(!c) kp.push_back(j); } for(int j:kp) E[i].push_back(j); }
  // E: the expansion P[n], cut to K columns (cov_expand, Lean, for all matrices).  S: smaller standard matrices have smaller values (val_lt, Lean).
  auto toP=[&](const Mat&B){ P q; memset(&q,0,sizeof q); q.n=B.size(); auto Q=parents(B); for(int m=0;m<N;m++) for(int j=0;j<q.n;j++) for(int i=Q[m][j];i>=0;i=Q[m][i]) st(q,m,i,j); return q; };
  if(RU>=2) for(int i=0;i<M;i++){ if(V[i].n<2) continue; Mat B=expand(A[i],K); if((int)B.size()>K) B.resize(K); add(i,toP(B)); }
  if(RU>=2){ vector<int> o; for(int i=0;i<M;i++) if(sd[i]) o.push_back(i); sort(o.begin(),o.end(),[&](int x,int y){return A[x]<A[y];}); for(size_t i=1;i<o.size();i++) E[o[i]].push_back(o[i-1]); }
  for(auto&e:E){ sort(e.begin(),e.end()); e.erase(unique(e.begin(),e.end()),e.end()); ne+=e.size(); } printf("edges %ld\n",ne); fflush(stdout);
  // SCC (iterative Tarjan); components are numbered sinks first
  vector<int> num(M,0),low(M,0),co(M,-1),stk; int cnt=0,nc=0; for(int s0=0;s0<M;s0++) if(!num[s0]){ vector<pair<int,size_t>> cs{{s0,0}}; num[s0]=low[s0]=++cnt; stk.push_back(s0); while(!cs.empty()){ int v=cs.back().first; if(cs.back().second<E[v].size()){ int w=E[v][cs.back().second++]; if(!num[w]){ num[w]=low[w]=++cnt; stk.push_back(w); cs.push_back({w,0}); } else if(co[w]<0) low[v]=min(low[v],num[w]); } else { cs.pop_back(); if(!cs.empty()) low[cs.back().first]=min(low[cs.back().first],low[v]); if(low[v]==num[v]){ for(;;){ int w=stk.back(); stk.pop_back(); co[w]=nc; if(w==v) break; } nc++; } } } }
  // lo = greatest standard below, hi = least standard above
  vector<int> lo(nc,-1),hi(nc,-1),own(nc,-1); long two=0; for(int i=0;i<M;i++) if(sd[i]){ if(own[co[i]]>=0){ two++; if(two<5) printf("CONTRADICTION: two standard in one class %s %s\n",s(A[i]).c_str(),s(A[own[co[i]]]).c_str()); } own[co[i]]=i; }
  vector<vector<int>> mem(nc); for(int i=0;i<M;i++) mem[co[i]].push_back(i); auto better=[&](int&x,int y,int sg){ if(y<0) return; if(x<0||(sg>0?A[x]<A[y]:A[y]<A[x])) x=y; };
  for(int c=0;c<nc;c++){ better(lo[c],own[c],1); for(int v:mem[c]) for(int w:E[v]) better(lo[c],lo[co[w]],1); if(own[c]>=0&&lo[c]!=own[c]) printf("CONTRADICTION: %s above %s\n",s(A[own[c]]).c_str(),s(A[lo[c]]).c_str()); }
  for(int c=nc-1;c>=0;c--){ better(hi[c],own[c],-1); for(int v:mem[c]) for(int w:E[v]) if(co[w]!=c) better(hi[co[w]],hi[c],-1); }
  printf("classes %d, two standard in one class: %ld\n",nc,two);
  for(int n=1;n<=min(L,K);n++){ long t=0,o=0,b=0; vector<int> bad; for(size_t i=at[n];i<at[n+1];i++){ t++; int c=co[i]; if(own[c]>=0) o++; else bad.push_back(i); } printf("%d points: %ld patterns, equivalent to a standard matrix %ld, not settled %zu\n",n,t,o,bad.size()); for(size_t x=0;x<bad.size()&&x<12;x++){ int i=bad[x],c=co[i]; printf("   %s : between %s and %s\n",s(A[i]).c_str(),lo[c]<0?"-":s(A[lo[c]]).c_str(),hi[c]<0?"?":s(A[hi[c]]).c_str()); } }
  { // is the order by the rules total on the patterns with at most L points?
    vector<int> cl; { set<int> t; for(size_t i=0;i<at[min(L,K)+1];i++) t.insert(co[i]); cl.assign(t.begin(),t.end()); } vector<int> rep(nc,-1); for(size_t i=0;i<at[min(L,K)+1];i++) if(rep[co[i]]<0) rep[co[i]]=i; int q=cl.size(); map<int,int> ix; for(int i=0;i<q;i++) ix[cl[i]]=i; vector<vector<char>> up(1); long inc=0,sh=0;
    vector<vector<char>> R(q,vector<char>(q,0)); for(int i=0;i<q;i++){ vector<char> seen(nc,0); vector<int> st{cl[i]}; seen[cl[i]]=1; while(!st.empty()){ int c=st.back(); st.pop_back(); for(int v:mem[c]) for(int w:E[v]) if(!seen[co[w]]){ seen[co[w]]=1; st.push_back(co[w]); } } for(int j=0;j<q;j++) R[i][j]=seen[cl[j]]; }
    // strict: P >= Q and not Q >= P in the rules; is Q with an isolated point on top also <= P ? (then e(Q) < e(P) is proved)
    if(L<K){ long str=0,nst=0; vector<int> tp(q); for(int j=0;j<q;j++){ P t=V[rep[cl[j]]]; t.n++; tp[j]=co[id[t]]; } for(int i=0;i<q;i++){ vector<char> seen(nc,0); vector<int> st{cl[i]}; seen[cl[i]]=1; while(!st.empty()){ int c=st.back(); st.pop_back(); for(int v:mem[c]) for(int w:E[v]) if(!seen[co[w]]){ seen[co[w]]=1; st.push_back(co[w]); } } if(seen[tp[i]]) printf("CONTRADICTION: %s above itself\n",s(A[rep[cl[i]]]).c_str()); for(int j=0;j<q;j++) if(j!=i&&R[i][j]){ if(seen[tp[j]]) str++; else if(nst++<40) printf("   only <=, not < : %s , %s\n",s(A[rep[cl[j]]]).c_str(),s(A[rep[cl[i]]]).c_str()); } } printf("pairs of classes ordered: strictly %ld, only <= %ld\n",str,nst); }
    for(int i=0;i<q;i++) for(int j=i+1;j<q;j++) if(!R[i][j]&&!R[j][i]){ inc++; if(sh++<400) printf("   not compared: %s , %s\n",s(A[rep[cl[i]]]).c_str(),s(A[rep[cl[j]]]).c_str()); } printf("order by the rules on patterns with <= %d points: %d classes, pairs not compared %ld of %ld\n",min(L,K),q,inc,(long)q*(q-1)/2); }
}
