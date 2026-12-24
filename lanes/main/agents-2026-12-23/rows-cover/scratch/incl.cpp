// incl.cpp: for tapes in increasing order (tapes.txt of gen.py) all pairs u<v by number: does the forest of the LARGER tape embed in that of the smaller one?
// A: injective, keeps labels, order and "is in the section of" in both directions (ordered tree inclusion). B: embedding of the terms first child / next sibling. C: moreover different children go to different children (Kruskal).
#include <bits/stdc++.h>
using namespace std;
struct T{int n;vector<int>par,lab,end,dir;vector<int>sib,ch;int cnt[32]={0};};
vector<T> t;
static bool DIR=getenv("DIR")!=0;static vector<char> m;static vector<int> nx;
bool incA(const T&U,const T&V,bool kr){ // match(u,v): the tree u embeds with root to root; C needs the root children distinct
  int a=U.n,b=V.n; m.assign(a*b,0); nx.assign((size_t)a*(b+2),b+1000);
  // nx[u][y]: least end of an occurrence of the tree u at a root v>=y
  vector<int> sub; vector<char> em; if(kr) em.assign((size_t)a*b,0);
  for(int u=a-1;u>=0;u--){
    for(int v=b-1;v>=0;v--){
      bool ok=U.lab[u]==V.lab[v] && U.end[u]-u<=V.end[v]-v;
      if(ok){
        if(!kr){int y=v+1;for(int c=U.ch[u];c>=0&&ok;c=U.sib[c]){int e=y<=b?nx[(size_t)c*(b+2)+y]:b+1000; if(DIR&&U.dir[c]){e=b+1000;for(int w=V.ch[v];w>=0;w=V.sib[w])if(w>=y&&m[(size_t)c*b+w])e=min(e,V.end[w]);} if(e>V.end[v]) ok=false; else y=e;}}
        else{int w=V.ch[v];for(int c=U.ch[u];c>=0&&ok;c=U.sib[c]){while(w>=0&&!em[(size_t)c*b+w])w=V.sib[w]; if(w<0)ok=false; else w=V.sib[w];}}
      }
      m[(size_t)u*b+v]=ok;
      if(!kr){int&r=nx[(size_t)u*(b+2)+v];r=nx[(size_t)u*(b+2)+v+1];if(ok)r=min(r,V.end[v]);}
      else{bool e=ok;for(int w=V.ch[v];w>=0&&!e;w=V.sib[w])e=em[(size_t)u*b+w];em[(size_t)u*b+v]=e;}
    }
  }
  // the forest has one root: row 0
  if(!kr) return nx[0]<=b; return em[0];
}
bool incB(const T&U,const T&V){int a=U.n,b=V.n;vector<char> e((size_t)(a+1)*(b+1),0); // index n = empty
  for(int v=0;v<=b;v++) e[(size_t)a*(b+1)+v]=1;
  auto f=[&](int u,int v)->char&{return e[(size_t)(u<0?a:u)*(b+1)+(v<0?b:v)];};
  for(int v=b-1;v>=0;v--)for(int u=a-1;u>=0;u--) f(u,v)= f(u,V.ch[v])||f(u,V.sib[v])||(U.lab[u]==V.lab[v]&&f(U.ch[u],V.ch[v])&&f(U.sib[u],V.sib[v]));
  return f(0,0);}
int main(int c,char**g){ifstream f("tapes.txt");string l;while(getline(f,l)){stringstream s(l);T x;int k;s>>k>>x.n;for(int i=0;i<x.n;i++){int p,q,d;s>>p>>q>>d;x.dir.push_back(d);x.par.push_back(p);x.lab.push_back(q);x.cnt[q]++;}
   x.end.assign(x.n,0);x.sib.assign(x.n,-1);x.ch.assign(x.n,-1);for(int i=0;i<x.n;i++)x.end[i]=i+1;for(int i=x.n-1;i>=0;i--)if(x.par[i]>=0){x.end[x.par[i]]=max(x.end[x.par[i]],x.end[i]);x.sib[i]=x.ch[x.par[i]];x.ch[x.par[i]]=i;}
   int roots=0;for(int p:x.par)roots+=p<0;if(roots!=1){puts("several roots");return 1;} t.push_back(x);}
 long n=t.size(),pos=0,up[3]={0},bad[3]={0};pair<int,int> ex[3];int best[3]={1<<30,1<<30,1<<30};
 bool ONLYA=getenv("ONLYA")!=0;
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){if(i==j)continue;if(ONLYA&&i<j)continue;auto&U=t[i];auto&V=t[j];if(U.n>V.n)continue;bool o=true;for(int q=0;q<32;q++)o&=U.cnt[q]<=V.cnt[q];if(!o)continue;
   bool r[3];r[0]=incA(U,V,false);r[1]=r[0]&&!ONLYA&&incB(U,V);r[2]=r[0]&&!ONLYA&&incA(U,V,true);
   for(int q=0;q<3;q++)if(r[q]){if(i<j)up[q]++;else{bad[q]++;if(U.n+V.n<best[q]){best[q]=U.n+V.n;ex[q]={i,j};}}}}
 for(int q=0;q<3;q++){printf("%c: pairs that embed upward %ld, embed although the first is LARGER %ld",'A'+q,up[q],bad[q]);if(bad[q])printf("; smallest: %d in %d (%d and %d rows)",ex[q].first,ex[q].second,t[ex[q].first].n,t[ex[q].second].n);puts("");}
 if(getenv("SHOW"))for(int i=0;i<n;i++)for(int j=0;j<i;j++){if(t[i].n<=t[j].n&&incA(t[i],t[j],false))printf("bad A %d %d\n",i,j);}
}
