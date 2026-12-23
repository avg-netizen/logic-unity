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

struct Sh{char c;int t,z;};
Sh dec(const string&w,int n){Sh s{w[0],0,0}; if(s.c=='S')sscanf(w.c_str()+1,"%d,%d",&s.t,&s.z); else if(w.size()>1)s.z=atoi(w.c_str()+1); return s;}
typedef tuple<int,int,int> Key;
Key key(const Sh&s,int n){ switch(s.c){case 'R':return Key(2,0,0);case 'N':return Key(s.z,0,0);case 'S':return Key(s.z,1,s.t);case 'K':case 'F':return Key(s.z,2,0);case 'V':return Key(n-1,3,0);} return Key(0,0,0);}
int main(int c,char**v){ L=atoi(v[1]); long maxs=atol(v[2]); P p=parse(getenv("START")); long st=0; int W=atoi(v[3]); map<string,long> bad; int ml=0;
 auto B=[&](string w,const vector<string>&t){ if(bad[w]++<4){printf("BAD %s step %ld: ",w.c_str(),st); for(size_t i=1;i<t.size();i++)printf("%s ",t[i].c_str()); puts("");}};
 mt19937 rng(atoi(v[4])); P start=p; int maxd=0; int walks=0;
 for(;st<maxs;st++){ int m=p.size(); vector<string> w(m+1); vector<Sh> g(m+3); for(int n=1;n<=m;n++){w[n]=shp(p[n-1],n);g[n]=dec(w[n],n);}
  { static vector<int> e,l,z; e.assign(m+1,0); l=e; z=e; static vector<int> lv; lv.assign(m+1,0); int KF=getenv("KF")?1:0;
   for(int n=3;n<=m;n++){ char ch=g[n].c; z[n]=ch=='R'?2:ch=='V'?n-1:g[n].z; e[n]=e[z[n]]+1; if(ch=='K'){auto&y=g[g[n].z]; lv[n]=y.c=='S'?lv[y.t]+1:y.c=='F'?0:1; ml=max(ml,lv[n]);} l[n]=ch=='R'?0:ch=='N'?1:ch=='S'?1+lv[g[n].t]:ch=='V'?100000:ch=='F'?10000+KF:10000; }
   for(int n=4;n<=m;n++)if(g[n].c=='S'){int t=g[n].t; for(int p=z[n];p>t;p=z[p])if(l[p]<=l[z[t]]){B("path",w);break;} else if(l[p]<l[n])B("path2",w); }
   // sib and std
   auto cmp=[&](int p,int q){ int ep=e[p],eq=e[q]; for(int i=1;;i++){ bool A=p+i<=m&&p+i>0&&e[p+i]>ep, Bb=q+i<=m&&e[q+i]>eq; if(!Bb)return 0; if(!A)return 1; int x=e[p+i]-ep,y=e[q+i]-eq; if(x!=y)return y>x?1:-1; if(l[p+i]!=l[q+i])return l[q+i]>l[p+i]?1:-1; } };
   for(int q=4;q<=m;q++){ int low=e[q],mn=l[q],me=e[q]; for(int p=q-1;p>=3;p--){ me=min(me,e[p]); if(me<e[p])continue; /* low */ if(l[p]<=mn){ if(l[p]>=1&&cmp(p,q)>0)B(l[p]==l[q]?"std":(q<m&&g[q+1].c=='V'?"directV":l[q]>=10000?"stdK":"stdS"),w); if(l[p]==0&&l[q]==0&&cmp(p,q)>0)B("std0",w);} if(e[p]==e[q]&&l[p]<l[q]&&low==e[q])B("sib",w); if(e[p]<low){low=e[p]; mn=min(mn,l[p]);} } }
   for(int q=4;q<=m;q++)if(g[q].c=='S'){int y=z[g[q].t]; if(q+1<=m&&g[q+1].c=='V')continue; if(cmp(y,q)>0)B("HL",w); if(e[y]>e[q])B("HLd",w);
     bool V1=g[m].c=='V'; (void)V1;}
   for(int q=4;q<=m;q++);
   for(int n=4;n<=m;n++)if(l[z[n]]==0&&z[n]>2&&l[n]!=1)B("R",w); }
  int cc=casev(p); if(cc==0||p.size()<7){p=start;walks++;continue;}
  int r=rng()%100; int cutp=getenv("CUT")?atoi(getenv("CUT")):15; if(r<cutp&&p.size()>8){ p.resize(p.size()-1-rng()%min<int>(6,p.size()-7)); } else p=nxt(p,cc);
  { int m=p.size(); int z=0; for(int n=m;n>=m-1&&n>3;n--){} (void)z; } }
 printf("walks %d ",walks); printf("steps %ld maxweight %d\n",st,ml); for(auto&x:bad)printf("%s:%ld ",x.first.c_str(),x.second); puts("");}
