// w5.cpp: census/scratch/fast.cpp with a width bound and three class tests. usage: w5 maxsteps maxrows < tapes ; or w5 maxsteps maxrows rows width
// end: z base, l limit call (rule 4), s/r step or row budget, L all rows before the last short (rank_low), T class Tri (Tri.ranked), S class Seated (seated_ranked), N no row (0,1,2,x,y) (rank 0 if there is a rank)
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
#include <iostream>
#include <algorithm>
using namespace std; typedef unsigned u; typedef unsigned long long ull;
struct Tape{ vector<u> d; vector<ull> o{0}; vector<u> s; size_t n()const{return s.size();}
 u*b(size_t i){return d.data()+o[i-1];} u len(size_t i)const{return o[i]-o[i-1];}
 void pop(){d.resize(o[o.size()-2]);o.pop_back();s.pop_back();} void end(u st){o.push_back(d.size());s.push_back(st);} void cut(size_t k){d.resize(o[k]);o.resize(k+1);s.resize(k);} };
static string sh(Tape&P,size_t lim=40){string r;char b[32];for(size_t i=1;i<=P.n();i++){if(i>lim){r+=" ...";break;}if(i>1)r+=' ';for(u k=0;k<P.len(i);k++){snprintf(b,32,k?",%u":"%u",P.b(i)[k]);r+=b;}snprintf(b,32,"/%u",P.s[i-1]);r+=b;}return r;}
struct Sim{ Tape P,N; size_t done=2; vector<u> t,T; u l;
 int rule(){ size_t m=P.n(); if(m==2)return 1; u n=P.len(m); u*e=P.b(m); l=P.s[m-1]; t.assign(e,e+n); u a=t[n-l-2],b=t[n-l-1]; if(!a)return 2; u dd=t[n-2]-a;
  bool f=t[0]==0&&t[1]==1&&t[2]==2; N.d.clear();N.o.assign(1,0);N.s.clear();
  for(u i=a;i<b;i++){ u L=P.len(i); u*q=P.b(i); for(u k=0;k<L;k++){ u x=q[k]; if(x>=a)x+=dd; else if(x<t[0]); else { auto it=lower_bound(t.begin(),t.end(),x); if(it==t.end()||*it!=x)return 2; x=*(it+l);} N.d.push_back(x);} N.end(P.s[i-1]); }
  if(f&&n==5)return 3; if(f&&n==6&&l==3)return 4; return 5; }
 // after pop: append N and complete all rows above `done`
 vector<ull> S; // shift for x = done+1+k: sum of c over completed rows below x
 void five(){ size_t p0=P.n(); size_t K=p0-done; Tape W=Tape(); // rows done+1..p0 of P and N are to be checked
  auto len=[&](size_t i){return i<=p0?P.len(i):N.len(i-p0);}; auto row=[&](size_t i){return i<=p0?P.b(i):N.b(i-p0);}; auto st=[&](size_t i){return (u)(i<=p0?P.s[i-1]:N.s[i-p0-1]);};
  size_t m=p0+N.n(); S.assign(m-done+3,0); W.d.reserve(N.d.size()+16); ull g=0;
  auto sf=[&](u x)->u{return x<=done?x:x+(u)S[x-done];}; // S[k] for x=done+k: completed rows i with done<i<x
  for(size_t i=done+1;i<=m;i++){ u L=len(i); u*e=row(i); u s=st(i); S[i-done]=g; T.clear();
   if(L%2==1&&L>3){ u pp=e[s-1],x=e[s]; for(;;){ u y=row(x)[len(x)-3]; if(pp<y&&y<x){T.push_back(y);x=y;} else break;} reverse(T.begin(),T.end()); }
   u c=T.size(); if(!c){ for(u k=0;k+2<L;k++)W.d.push_back(sf(e[k])); W.d.push_back(i+g); W.d.push_back(i+1+g); W.end(s); }
   else { for(u q=1;q<=c+1;q++){ u h=min(q,c); for(u k=0;k<s;k++)W.d.push_back(sf(e[k])); for(u k=0;k<h;k++)W.d.push_back(sf(T[k])); for(u k=s;k<2*s-1;k++)W.d.push_back(sf(e[k])); for(u j=0;j<=q;j++)W.d.push_back(i+j+g); W.end(s+h);} g+=c; } }
  P.cut(done); ull base=P.d.size(); P.d.insert(P.d.end(),W.d.begin(),W.d.end()); for(size_t k=1;k<W.o.size();k++)P.o.push_back(base+W.o[k]); P.s.insert(P.s.end(),W.s.begin(),W.s.end()); if(!g)done=P.n(); (void)K; }
};
static bool shortpre(Tape&P){for(size_t i=1;i<P.n();i++)if(P.len(i)>4)return false;return true;}
static bool nosucc(Tape&P){for(size_t i=1;i<=P.n();i++){u*b=P.b(i);if(P.len(i)==5&&b[0]==0&&b[1]==1&&b[2]==2)return false;}return true;}
// row i (from 1) with five entries has to be (x,i-2,i-1,i,i+1) after (x,i-2,i-1) and (x,i-2,i-1,i)
static bool grp(Tape&P,size_t i){ if(i<3||P.len(i)!=5||P.len(i-1)!=4||P.len(i-2)!=3||P.s[i-1]!=2)return false; u*r=P.b(i),*a=P.b(i-1),*b=P.b(i-2); return r[1]==i-2&&r[2]==i-1&&a[0]==r[0]&&a[1]==r[1]&&b[0]==r[0]&&b[1]==r[1]; }
static bool tri(Tape&P,bool seated){ vector<char> bad(P.n()+3,0); for(size_t i=1;i<=P.n();i++){ u L=P.len(i); u*b=P.b(i); if(L>5)return false;
  if(seated){ if(L<=4&&bad[b[L-3]])return false; } else for(u k=0;k<L;k++)if(b[k]<i&&bad[b[k]])return false;
  if(L==5){ if(!grp(P,i))return false; bad[i-1]=bad[i]=1; } } return true; }
int main(int c,char**v){ ull ms=strtoull(v[1],0,10),mr=strtoull(v[2],0,10); vector<vector<pair<vector<u>,u>>> L; bool show=true;
 if(c<4){ string s; while(getline(cin,s)){ vector<pair<vector<u>,u>> t; size_t i=0; while(i<s.size()){ vector<u> r; for(;;){u x=0;while(i<s.size()&&isdigit(s[i]))x=x*10+s[i++]-'0';r.push_back(x);if(s[i]==','){i++;continue;}break;} i++;u x=0;while(i<s.size()&&isdigit(s[i]))x=x*10+s[i++]-'0';i++;t.push_back({r,x});} if(t.size())L.push_back(t);} }
 else { u n=atoi(v[3]),wd=c>4?atoi(v[4]):99; L.push_back({{{0,1,2},1},{{0,1,2,3},1}}); for(u m=3;m<=n;m++){ decltype(L) K; for(auto&t:L)for(u q=1;q<(1u<<m);q++){ vector<u> r; for(u x=0;x<m;x++)if(q>>x&1)r.push_back(x); r.push_back(m);r.push_back(m+1); u k=r.size(); if(k>wd)continue; vector<u> S; if(k%2)S={k/2}; else if(k==4)S={1}; else S={k/2-1,k/2}; for(u s:S){ auto w=t; w.push_back({r,s}); K.push_back(w);} } L=K; } }
 for(auto&t:L){ Sim S; for(auto&r:t){ for(u x:r.first)S.P.d.push_back(x); S.P.end(r.second);} string name=sh(S.P); ull n=0,su=0; size_t mx=t.size(); char e; Tape ref=S.P; ull mark=1;
  for(;;){ if(!getenv("NOCLASS")&&(n<64||(n&(n-1))==0)){ if(S.P.n()>2){ if(shortpre(S.P)){u k=S.P.n();e='L';if(S.P.len(k)==5&&S.P.b(k)[2]==2)su++;break;} if(tri(S.P,false)){e='T';break;} if(tri(S.P,true)){e='S';break;} } } int r=S.rule(); if(r==1){e='z';break;} if(r==4){e='l';break;} if(n>=ms){e='s';break;} if(S.P.n()>mr){e='r';break;} n++;
   S.P.pop(); if(S.done>S.P.n())S.done=S.P.n(); if(r==3)su++; if(r==5){ S.five(); mx=max(mx,S.P.n()); }
   if(n==mark){ref=S.P;mark*=2;} else if(S.P.n()==ref.n()&&S.P.d.size()==ref.d.size()&&S.P.d.back()==ref.d.back()&&S.P.d==ref.d&&S.P.s==ref.s){e='c';break;} }
  printf("%c%c %llu %llu %zu %s -> %s\n",e,nosucc(S.P)?'0':'+',n,su,mx,name.c_str(),e=='z'?"-":sh(S.P,e==(char)108?100000:40).c_str()); fflush(stdout); }
}
