// all tapes with <= L rows of the chain cones: the truncated walk; counts by level; statistics of the prefix tree
#include <bits/stdc++.h>
using namespace std; typedef vector<int> R; struct Row{R s;int l;bool operator==(const Row&o)const{return l==o.l&&s==o.s;}}; typedef vector<Row> P;
int fe(const R&t,int k){int i=max((int)t.size()-k,0);return i<(int)t.size()?t[i]:0;}
int apE(const R&t,int l,int x){ if(fe(t,l+1)<x)return -1; if(x<(t.size()?t[0]:0))return x; if(x<fe(t,l+2)){auto it=find(t.begin(),t.end(),x); if(it==t.end())return -1; int j=it-t.begin()+l; return j<(int)t.size()?t[j]:0;} return fe(t,2)+x-fe(t,l+2);}
bool copied(const P&p,P&out){ if(p.size()==2||p.empty())return false; const R&t=p.back().s;int l=p.back().l; if((int)t.size()<l+2||fe(t,l+2)<1)return false; int a=fe(t,l+2),b=fe(t,l+1); out.assign(p.begin(),p.end()-1); for(int i=a-1;i<b-1&&i<(int)p.size();i++){Row r;r.l=p[i].l; for(int x:p[i].s){int y=apE(t,l,x);if(y<0)return false;r.s.push_back(y);} out.push_back(r);} return true;}
int casev(const P&p){ if(p.size()==2)return 0; P q; if(!copied(p,q))return 1; auto&s=p.back().s; bool z=s.size()>=3&&s[0]==0&&s[1]==1&&s[2]==2; if(z&&s.size()==6&&p.back().l==3)return 3; if(z&&s.size()==5)return 2; return 4;}
bool suit(const R&s){return s.size()>3&&s.size()%2==1;}
P fullcomp(const P&p,int i){ if(!(0<=i-1&&i-1<(int)p.size()))return p; const R&s=p[i-1].s;int l=p[i-1].l; int lo=s[l>=1?l-1:0],x=s[l],f=s[l]; vector<int> r; while(f>0&&lo<x){r.push_back(x); x=(x-1>=0&&x-1<(int)p.size())?fe(p[x-1].s,3):0; f--;} r.push_back(x); vector<int> T; for(int k=1;k+1<(int)r.size();k++)T.push_back(r[k]); sort(T.begin(),T.end()); int u=T.size(); if(!u)return p; P o(p.begin(),p.begin()+i-1); for(int q=0;q<=u;q++){int m=min(q+1,u); Row w; w.s.assign(s.begin(),s.begin()+l); w.s.insert(w.s.end(),T.begin(),T.begin()+m); w.s.insert(w.s.end(),s.begin()+l,s.end()-1); for(int e=i+1;e<i+1+q+1;e++)w.s.push_back(e); w.l=l+m; o.push_back(w);} for(int k=i;k<(int)p.size();k++){Row w=p[k]; for(int&e:w.s)if(i<e)e+=u; o.push_back(w);} return o;}
P M(const P&p){P q;copied(p,q);P c=q; for(int k=(int)c.size()-1;k>=0;k--)if(suit(c[k].s))q=fullcomp(q,k+1); return q;}
// shapes
struct K{char c;int a,b;};
K rootkd(int n){ if(n<=2)return{'B',0,0}; if(n==3)return{'R',0,0}; if(n==4)return{'N',3,0}; if(n==5)return{'K',4,0}; if(n==6)return{'F',5,0}; if(n==7)return{'K',6,0}; if(n==8)return{'N',6,0}; if(n==9)return{'K',4,0}; if(n%2==0)return{'N',9,0}; if(n%6==5)return{'F',9,0}; return{'S',9,n-2};}
int pt(const vector<K>&g,int n){K k=g[n]; if(k.c=='B'||k.c=='V')return n-1; if(k.c=='R')return 2; return k.c=='S'?k.b:k.a;}
P mkp(const vector<K>&ks){vector<K> g(1);P p; int m=ks.size(); for(int n=1;n<=m;n++){g.push_back(ks[n-1]);K k=g[n];Row r; if(k.c=='B')r=n==1?Row{{0,1,2},1}:Row{{0,1,2,3},1}; else if(k.c=='R')r=Row{{0,1,2,n,n+1},2}; else if(k.c=='N')r=Row{{0,1,2,k.a,n,n+1},3}; else if(k.c=='K')r=Row{{pt(g,k.a),k.a,n,n+1},1}; else if(k.c=='F')r=Row{{pt(g,pt(g,k.a)),pt(g,k.a),k.a,n,n+1},2}; else r=Row{{pt(g,pt(g,k.a)),pt(g,k.a),k.a,k.b,n,n+1},3}; p.push_back(r);} return p;}
P fam(int m){vector<K> k; for(int n=1;n<=m;n++)k.push_back(rootkd(n)); return mkp(k);}
P parse(string t){vector<K> k; stringstream ss(t); string w; while(ss>>w){K x{w[0],0,0}; if(w.size()>1)sscanf(w.c_str()+1,"%d,%d",&x.a,&x.b); k.push_back(x);} return mkp(k);}
string shp(const Row&r,int n){ auto&s=r.s; if(n<=2)return "B"; bool z=s[0]==0&&s[1]==1&&s[2]==2; char b[40]; if(z&&s.size()==5)return "R"; if(z&&s.size()==6){sprintf(b,"N%d",s[3]);return b;} if(s.size()==4){sprintf(b,"K%d",s[1]);return b;} if(s.size()==5){sprintf(b,"F%d",s[2]);return b;} if(s.size()==6){sprintf(b,"S%d,%d",s[2],s[3]);return b;} return "V";}
int L; P nxt(const P&p,int c){ if(c==1||c==2)return P(p.begin(),p.end()-1); if(c==4){P q=M(p); if((int)q.size()>L)q.resize(L); return q;} int a=fe(p.back().s,3); P q(p.begin(),p.end()-1); int rounds=0; while((int)q.size()<L||rounds<1){int n=q.size();P w=q; w.push_back(Row{{a,n+1,n+2},1}); P o; if(!copied(w,o)){puts("undef");exit(1);} q=o;rounds++;} q.resize(L); return q;}

struct Nd{int kind,l,z,t;}; // kind 0 R,1 N,2 S,3 K,4 F ; l level
struct T{vector<Nd> g; vector<vector<int>> ch; vector<int> lab; string s;};
int VAR=3;
int lb(int kind,int l){ if(VAR>=5&&kind==4)return 100; if(kind==0)return 0; if(kind==1)return 1; if(kind==2)return 1+l; return 100; } // gap label
bool same(const Nd&a,const Nd&b){ if(VAR>=5) return lb(a.kind,a.l)<=lb(b.kind,b.l); if(VAR==0)return a.kind==b.kind; if(VAR==3)return a.kind==b.kind&&(a.kind==2?a.l<=b.l:a.l<=b.l); if(VAR==4) return a.kind==b.kind&&(a.kind!=2||a.l==b.l); return a.kind==b.kind&&a.l==b.l;}
bool GAP(){return VAR>=2;}
// E[i][q]: subtree i of U embeds with root exactly at q; D[i][q]: subtree i embeds in subtree q (with path condition)
bool emb(const T&U,const T&V){ int n=U.g.size(),m=V.g.size(); static vector<vector<char>> E,D; E.assign(n,vector<char>(m,0)); D=E;
 auto lists=[&](const vector<int>&a,const vector<int>&b){ size_t j=0; for(size_t i=0;i<a.size();i++){ while(j<b.size()&&!D[a[i]][b[j]])j++; if(j==b.size())return false; j++;} return true;};
 for(int i=n-1;i>=0;i--)for(int q=m-1;q>=0;q--){ if(i<2||q<2){ if(i==1&&q==1)E[1][1]=lists(U.ch[1],V.ch[1]); continue;} E[i][q]=same(U.g[i],V.g[q])&&lists(U.ch[i],V.ch[q]); bool d=E[i][q]; if(!d&&(!GAP()||lb(V.g[q].kind,V.g[q].l)>=lb(U.g[i].kind,U.g[i].l)))for(int c:V.ch[q])if(D[i][c]){d=true;break;} D[i][q]=d;}
 return E[1][1]; }

T mkT(const P&a){ T t; int n=a.size(); t.g.resize(n+1); t.ch.resize(n+1); vector<string> w(n+1); for(int i=1;i<=n;i++){w[i]=shp(a[i-1],i); t.s+=w[i]+" "; Nd x{0,0,1,0}; char k=w[i][0]; if(i<=2)x={9,0,0,0}; else if(k=='R')x={0,0,2,0}; else if(k=='N')x={1,0,atoi(w[i].c_str()+1),0}; else if(k=='K')x={3,0,atoi(w[i].c_str()+1),0}; else if(k=='F')x={4,0,atoi(w[i].c_str()+1),0}; else {x.kind=2; sscanf(w[i].c_str()+1,"%d,%d",&x.t,&x.z);}
   if(k=='K'){Nd&y=t.g[x.z]; x.l= y.kind==4?0:(y.kind==2?t.g[y.t].l+1:1);} if(k=='F')x.l=t.g[x.z].l; if(k=='S')x.l=t.g[x.t].l; t.g[i]=x; if(i>=3)t.ch[x.z].push_back(i);} t.g[1]=t.g[2]; t.ch[1]=t.ch[2]; return t;}
// lexicographic comparison of the whole tapes by (depth, number)
int lex(const T&A,const T&Bb){ auto dp=[&](const T&X){vector<int> d(X.g.size()); for(size_t i=3;i<X.g.size();i++)d[i]=d[X.g[i].z]+1; return d;}; auto da=dp(A),db=dp(Bb); auto N=[&](const Nd&x){return x.kind==0?0:x.kind==1?1:x.kind==2?1+x.l:100;}; for(size_t i=3;;i++){ bool a=i<A.g.size(),b=i<Bb.g.size(); if(!a)return b?-1:0; if(!b)return 1; if(da[i]!=db[i])return da[i]<db[i]?-1:1; int x=N(A.g[i]),y=N(Bb.g[i]); if(x!=y)return x<y?-1:1; } }
int main(int c,char**v){ L=atoi(v[1]); VAR=atoi(v[2]); int cnt=atoi(v[3]); mt19937 rng(atoi(v[4])); int gapst=atoi(v[5]); P start=parse(getenv("START")),p=start; map<string,T> col; long st=0; int cutp=getenv("CUT")?atoi(getenv("CUT")):15;
 while((int)col.size()<cnt&&st<20000000){ st++; int cc=casev(p); if(cc==0||p.size()<7){p=start;continue;} int r=rng()%100; if(r<cutp&&p.size()>8)p.resize(p.size()-1-rng()%min<int>(6,p.size()-7)); else p=nxt(p,cc); if(rng()%gapst==0&&p.size()>6&&casev(p)!=1){ P q=p; T t=mkT(q); bool hasV=t.s.find('V')!=string::npos; if(!hasV)col[t.s]=t; } }
 vector<T> ts; int ml=0; for(auto&x:col){ts.push_back(x.second); for(auto&n:x.second.g)ml=max(ml,n.l);} long good=0,bad=0; int show=5; for(size_t i=0;i<ts.size();i++)for(size_t j=0;j<ts.size();j++)if(i!=j&&emb(ts[i],ts[j])){ if(lex(ts[i],ts[j])<=0)good++; else {bad++; if(show-->0)printf("BAD %s INTO %s\n",ts[i].s.c_str(),ts[j].s.c_str());}}
 printf("tapes %zu level %d good %ld bad %ld\n",ts.size(),ml,good,bad); }
