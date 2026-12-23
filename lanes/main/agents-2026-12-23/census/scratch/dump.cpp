// sim.cpp: follows the unary calls of valid tapes by the rules of RoadCrossRootPlain (rules 1, 2, 3, 5); stops at a tape under rule 4.
// usage: sim n maxsteps maxrows [from to [part parts]]   all valid tapes with n rows (or those with index from <= i < to)
//        sim - maxsteps maxrows                          tapes from stdin, one a line, "0,1,2/1 0,1,2,3/1 ..."
// output: end steps successors maxrows tape -> endtape     end: z two rows, l rule 4, s budget of steps, r budget of rows, c a cycle
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <string>
#include <iostream>
#include <algorithm>
using namespace std; typedef unsigned u; typedef unsigned long long ull;
struct Row{ vector<u> e; u s; bool operator==(const Row&o)const{return s==o.s&&e==o.e;} };
typedef vector<Row> Tape;
static string sh(const Tape&t,size_t lim=40){ string o; char b[32]; size_t i=0; for(auto&r:t){ if(i++==lim){o+=" ...";break;} if(i>1)o+=' '; for(size_t k=0;k<r.e.size();k++){snprintf(b,32,k?",%u":"%u",r.e[k]);o+=b;} snprintf(b,32,"/%u",r.s);o+=b;} return o; }
// numbers of the walk from the middle entry, increasing; row numbers from 1
static void met(const Tape&P,u p,u x,vector<u>&T){ T.clear(); for(;;){ const auto&r=P[x-1].e; u y=r[r.size()-3]; if(p<y&&y<x){T.push_back(y);x=y;} else break; } reverse(T.begin(),T.end()); }
struct Sim{ Tape P; size_t done=2; vector<Row> C; vector<u> T;
 // rule: 1..5; for 5 the copies are in C
 int rule(){ if(P.size()==2)return 1; const Row&t=P.back(); size_t n=t.e.size(); u l=t.s; u a=t.e[n-(l+2)],b=t.e[n-(l+1)]; if(a==0)return 2; u d=t.e[n-2]; C.clear();
  for(u i=a;i<b;i++){ Row r=P[i-1]; for(u&x:r.e){ if(x>=a)x+=d-a; else if(x<t.e[0]); else { auto it=lower_bound(t.e.begin(),t.e.end(),x); if(it==t.e.end()||*it!=x)return 2; x=*(it+l);} } C.push_back(move(r)); }
  bool f=t.e[0]==0&&t.e[1]==1&&t.e[2]==2; if(f&&n==5)return 3; if(f&&n==6&&l==3)return 4; return 5; }
 void complete(size_t i){ Row r=P[i-1]; u l=r.s; met(P,r.e[l-1],r.e[l],T); size_t c=T.size(); if(!c)return; vector<Row> N;
  for(size_t q=1;q<=c;q++){ Row w; w.s=l+q; w.e.assign(r.e.begin(),r.e.begin()+l); w.e.insert(w.e.end(),T.begin(),T.begin()+q); w.e.insert(w.e.end(),r.e.begin()+l,r.e.begin()+2*l-1); for(size_t j=0;j<=q;j++)w.e.push_back(i+j); N.push_back(w);} 
  Row w; w.s=l+c; w.e.assign(r.e.begin(),r.e.begin()+l); w.e.insert(w.e.end(),T.begin(),T.end()); w.e.insert(w.e.end(),r.e.begin()+l,r.e.begin()+2*l-1); for(size_t j=0;j<=c+1;j++)w.e.push_back(i+j); N.push_back(w);
  for(size_t k=i;k<P.size();k++)for(u&x:P[k].e)if(x>i)x+=c;
  P.erase(P.begin()+i-1); P.insert(P.begin()+i-1,N.begin(),N.end()); }
 // rows up to `done` are known to be unchanged by completing
 void all(){ size_t n=P.size(); size_t g=0; for(size_t i=n;i>done;i--){ if(P[i-1].e.size()%2==1&&P[i-1].e.size()>3){ size_t m=P.size(); complete(i); g+=P.size()-m; } } if(!g)done=P.size(); }
};
int main(int c,char**v){ ull ms=strtoull(v[2],0,10); size_t mr=strtoull(v[3],0,10); vector<Tape> L;
 if(v[1][0]=='-'){ string s; while(getline(cin,s)){ Tape t; size_t i=0; while(i<s.size()){ Row r; r.s=0; for(;;){ u x=0; while(i<s.size()&&isdigit(s[i]))x=x*10+s[i++]-'0'; r.e.push_back(x); if(s[i]==','){i++;continue;} break; } i++; u x=0; while(i<s.size()&&isdigit(s[i]))x=x*10+s[i++]-'0'; r.s=x; i++; t.push_back(r);} if(t.size())L.push_back(t);} }
 else { int n=atoi(v[1]); L.push_back({{{0,1,2},1},{{0,1,2,3},1}}); for(int m=3;m<=n;m++){ vector<Tape> K; for(auto&t:L)for(u q=1;q<(1u<<m);q++){ Row r; for(int x=0;x<m;x++)if(q>>x&1)r.e.push_back(x); r.e.push_back(m);r.e.push_back(m+1); size_t k=r.e.size(); vector<u> S; if(k%2)S={(u)(k/2)}; else if(k==4)S={1}; else S={(u)(k/2-1),(u)(k/2)}; for(u s:S){ r.s=s; Tape w=t; w.push_back(r); K.push_back(w);} } L=K; }
  size_t A=c>4?strtoull(v[4],0,10):0,B=c>5?strtoull(v[5],0,10):L.size(); u p=c>6?atoi(v[6]):0,ps=c>7?atoi(v[7]):1; vector<Tape> K; for(size_t i=A;i<B&&i<L.size();i++)if(i%ps==p)K.push_back(L[i]); L=K; }
 for(auto&t:L){ Sim S; S.P=t; ull n=0,su=0; size_t mx=t.size(); char e; Tape ref=t; ull mark=1;
  for(;;){ int r=S.rule(); if(r==1){e='z';break;} if(r==4){e='l';break;} if(n>=ms){e='s';break;} if(S.P.size()>mr){e='r';break;} n++;
   fprintf(stderr,"%llu %s\n",n-1,sh(S.P,1000).c_str());
   S.P.pop_back(); if(S.done>S.P.size())S.done=S.P.size(); if(r==3)su++; if(r==5){ S.P.insert(S.P.end(),S.C.begin(),S.C.end()); S.all(); mx=max(mx,S.P.size()); }
   if(n==mark){ref=S.P;mark*=2;} else if(S.P.size()==ref.size()&&S.P.back()==ref.back()&&S.P==ref){e='c';break;} }
  printf("%c %llu %llu %zu %s -> %s\n",e,n,su,mx,sh(t).c_str(),e=='z'?"-":sh(S.P).c_str()); fflush(stdout); }
}
