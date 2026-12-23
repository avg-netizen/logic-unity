// hit.cpp: the step of orb.cpp; as fast.cpp, with a table of the tapes met with at most 60 rows (full tapes, no hash collisions); a chain that meets an earlier one takes its end.
// fields: end steps successors maxrows orbit tape -> end tape; orbit: number of the first chain with this end part
// as sim.cpp, one flat array, all completions of a step in one pass. usage: fast maxsteps maxrows < tapes ; or fast maxsteps maxrows n [part parts]
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <string>
#include <iostream>
#include <algorithm>
#include <unordered_map>
#include <string_view>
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

// usage: hit leaves.txt n maxsteps maxrows [prefixes.txt [rows added]]: follows the unary calls of every tape with n rows (or of every tape with one row more over the given prefixes)
// and prints those that meet a tape of leaves.txt (lines: tag tape)
#include <unordered_map>
typedef vector<pair<vector<u>,u>> Tp;
static Tp parse(const string&s,size_t i){ Tp t; while(i<s.size()){ vector<u> r; for(;;){u x=0;while(i<s.size()&&isdigit(s[i]))x=x*10+s[i++]-'0';r.push_back(x);if(i<s.size()&&s[i]==','){i++;continue;}break;} i++;u x=0;while(i<s.size()&&isdigit(s[i]))x=x*10+s[i++]-'0';i++;t.push_back({r,x});} return t; }
#include <fstream>
#include <functional>
static string key(const Tape&P){ string k((char*)P.d.data(),P.d.size()*4); k.append((char*)P.s.data(),P.s.size()*4); return k; }
static void load(Tape&P,const Tp&t){ P.d.clear();P.o.assign(1,0);P.s.clear(); for(auto&r:t){ for(u x:r.first)P.d.push_back(x); P.end(r.second);} }
int main(int c,char**v){ unordered_map<string,string> H; size_t lo=999,hi=0; { ifstream f(v[1]); string s; while(getline(f,s)){ size_t i=s.find(' '); Tape P; load(P,parse(s,i+1)); H[key(P)]=s.substr(0,i); lo=min(lo,P.n()); hi=max(hi,P.n()); } }
 u n=atoi(v[2]); ull ms=strtoull(v[3],0,10),mr=strtoull(v[4],0,10); vector<Tp> L; ull tot=0,hits=0;
 auto rows=[&](u m,auto f){ for(u q=1;q<(1u<<m);q++){ vector<u> r; for(u x=0;x<m;x++)if(q>>x&1)r.push_back(x); r.push_back(m);r.push_back(m+1); u k=r.size(); if(k%2)f(r,k/2); else if(k==4)f(r,1u); else { f(r,k/2-1); f(r,k/2);} } };
 auto test=[&](const Tp&t){ tot++; Sim S; load(S.P,t); string name; for(ull k=0;;k++){ if(S.P.n()>=lo&&S.P.n()<=hi){ auto it=H.find(key(S.P)); if(it!=H.end()){ Tape Q; load(Q,t); hits++; printf("%s %zu %llu %s -> %s\n",it->second.c_str(),t.size(),k,sh(Q).c_str(),sh(S.P).c_str()); return; } }
   int r=S.rule(); if(r==1||r==4||r==2||k>=ms||S.P.n()>mr)return; S.P.pop(); if(S.done>S.P.n())S.done=S.P.n(); if(r==5)S.five(); } };
 if(c>5){ ifstream f(v[5]); string s; while(getline(f,s))L.push_back(parse(s,0)); }
 else { L.push_back({{{0,1,2},1},{{0,1,2,3},1}}); for(u m=3;m<n;m++){ decltype(L) K; for(auto&t:L)rows(m,[&](vector<u>&r,u s){ auto w=t; w.push_back({r,s}); K.push_back(w); }); L=K; } }
 u add=c>6?atoi(v[6]):1; function<void(const Tp&,u)> go=[&](const Tp&t,u a){ rows(t.size()+1,[&](vector<u>&r,u s){ auto w=t; w.push_back({r,s}); if(a==1)test(w); else go(w,a-1); }); };
 if(c>6){ for(auto&t:L)go(t,add); fprintf(stderr,"%llu tapes, %llu hits\n",tot,hits); return 0; }
 for(auto&t:L){ u m=t.size()+1; rows(m,[&](vector<u>&r,u s){ auto w=t; w.push_back({r,s}); test(w); }); }
 fprintf(stderr,"%llu tapes, %llu hits\n",tot,hits);
}
