// incl2.cpp: tapes.txt and terms.txt of skel.py, each with the number of its value. For each pair (U,V), U != V:
// R: is there a map of the kept rows that is increasing, keeps the labels, keeps "is in the section of" in both directions, and keeps the parent of a direct row?   E: does the term theta(U) embed in theta(V)?
#include <bits/stdc++.h>
using namespace std;
struct T{int n;int k;vector<int>par,lab,end,dir,sib,ch;int cnt[12]={0};vector<array<int,4>> th;};
static bool strict=getenv("STRICT")!=nullptr;vector<T> t;static vector<char> m;static vector<int> nx;
bool incA(const T&U,const T&V){int a=U.n,b=V.n;const int I=b+1000;m.assign((size_t)a*b,0);nx.assign((size_t)a*(b+2),I);
  for(int u=a-1;u>=0;u--)for(int v=b-1;v>=0;v--){
      bool ok=U.lab[u]==V.lab[v]&&U.end[u]-u<=V.end[v]-v;int y=v+1;
      for(int c=U.ch[u];c>=0&&ok;c=U.sib[c]){int e=I;if(U.dir[c]==0||U.dir[c]==3)e=y<=b?nx[(size_t)c*(b+2)+y]:I;else if(U.dir[c]==2){for(int w=V.ch[v];w>=0;w=V.sib[w])if((strict?V.dir[w]==2:V.dir[w]!=3)&&V.end[w]>y){int g=nx[(size_t)c*(b+2)+max(y,w)];if(g<=V.end[w]){e=g;break;}}}else for(int w=V.ch[v];w>=0;w=V.sib[w])if(w>=y&&m[(size_t)c*b+w])e=min(e,V.end[w]);if(e>V.end[v])ok=false;else y=e;}
      m[(size_t)u*b+v]=ok;int&r=nx[(size_t)u*(b+2)+v];r=nx[(size_t)u*(b+2)+v+1];if(ok)r=min(r,V.end[v]);}
  return nx[0]<=b;}
bool te(const T&U,const T&V){int a=U.th.size(),b=V.th.size();static vector<char>e;e.assign((size_t)a*b,0);
  for(int v=b-1;v>=0;v--)for(int u=a-1;u>=0;u--){auto&x=U.th[u];auto&y=V.th[v];bool r=false;if(y[0]>=10)r=x[0]==y[0];else{for(int i=1;i<4&&!r;i++)r=e[(size_t)u*b+y[i]];if(!r&&x[0]==y[0])r=e[(size_t)x[1]*b+y[1]]&&e[(size_t)x[2]*b+y[2]]&&e[(size_t)x[3]*b+y[3]];}e[(size_t)u*b+v]=r;}
  return e[0];}
int main(){string O=getenv("OUT")?getenv("OUT"):"";ifstream f(O+"tapes.txt"),h(O+"terms.txt");string l;while(getline(f,l)){stringstream s(l);T x;s>>x.k>>x.n;for(int i=0;i<x.n;i++){int p,q,d;s>>p>>q>>d;x.par.push_back(p);x.lab.push_back(q);x.dir.push_back(d);x.cnt[q]++;}
   getline(h,l);stringstream g(l);int z;g>>z;for(int i=0;i<z;i++){array<int,4>w;for(int j=0;j<4;j++)g>>w[j];x.th.push_back(w);}
   x.end.assign(x.n,0);x.sib.assign(x.n,-1);x.ch.assign(x.n,-1);for(int i=0;i<x.n;i++)x.end[i]=i+1;for(int i=x.n-1;i>=0;i--)if(x.par[i]>=0){x.end[x.par[i]]=max(x.end[x.par[i]],x.end[i]);x.sib[i]=x.ch[x.par[i]];x.ch[x.par[i]]=i;}
   t.push_back(x);}
 int bs=1<<30,bi=0,bj=0,ts=1<<30,ti=0,tj=0;long n=t.size(),up=0,bad=0,eu=0,eb=0,no=0;
 for(int i=0;i<n;i++)for(int j=0;j<n;j++){if(i==j)continue;auto&U=t[i];auto&V=t[j];bool E=U.th.size()<=V.th.size()&&te(U,V);bool R=U.n<=V.n;for(int q=0;q<12&&R;q++)R=U.cnt[q]<=V.cnt[q];if(R)R=incA(U,V);
   if(R){if(U.k<=V.k)up++;else{bad++;if(U.n+V.n<bs)bs=U.n+V.n,bi=i,bj=j;}}if(E){if(U.k<=V.k)eu++;else if(eb++<8)printf("LARGER term embeds: %d in %d\n",i,j);if(!R){no++;if(U.n+V.n<ts)ts=U.n+V.n,ti=i,tj=j;}}}
 printf("tapes %ld; rows cover: %ld, against the order %ld; terms embed: %ld, against the order %ld, without a map of the rows %ld\n",n,up,bad,eu,eb,no);if(bad)printf("smallest pair against the order: %d in %d (%d and %d kept rows)\n",bi,bj,t[bi].n,t[bj].n);if(no)printf("smallest pair of terms without a map: %d in %d\n",ti,tj);}
