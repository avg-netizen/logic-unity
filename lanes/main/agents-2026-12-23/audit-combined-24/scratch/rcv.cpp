// decides RCv for all ordered pairs of tapes, by the uniqueness of the parent row from the leaves upwards (nodes are in preorder, a child has a larger number)
#include <bits/stdc++.h>
using namespace std;
struct N{int k,l,p[7];};struct T{int c;vector<N>v;vector<int>end;};
int main(int a,char**b){ifstream f(b[1]);string s;vector<T>t;while(getline(f,s)){stringstream z(s);T x;int n;z>>x.c>>n;x.v.resize(n);for(auto&q:x.v){z>>q.k>>q.l;for(int&i:q.p)z>>i;}
 x.end.assign(n,0);for(int i=n-1;i>=0;i--){int e=i+1;for(int c:x.v[i].p)if(c>=0)e=max(e,x.end[c]);x.end[i]=e;}t.push_back(x);}
 long cov=0,ag=0,eq=0,rf=0,nr=0,m=t.size();vector<char>ok;vector<string>ex;ofstream g(a>2?b[2]:"/dev/null");
 for(int u=0;u<m;u++){auto&U=t[u].v;int n=U.size();if(!n)nr++;for(int w=0;w<m;w++){auto&V=t[w].v;int k=V.size();ok.assign((size_t)n*k,0);
  for(int i=n-1;i>=0;i--)for(int x=0;x<k;x++){if(U[i].k!=V[x].k)continue;bool r=true;for(int s=0;s<7&&r;s++){int p=U[i].p[s];if(p<0)continue;int q=V[x].p[s];if(q<0){r=false;break;}
    bool e=false;for(int y=q;y<t[w].end[q]&&!e;y++)if(ok[(size_t)p*k+y]){if(U[p].k<2&&U[p].l>=0&&U[i].l>=0&&V[y].l>=0&&V[x].l>=0&&U[p].l+V[x].l>V[y].l+U[i].l)continue;e=true;}r=e;}ok[(size_t)i*k+x]=r;}
  bool c=n==0;for(int x=0;x<k&&!c;x++)c=ok[x]&&(U[0].l<0||V[x].l<0||U[0].l<=V[x].l);
  if(c){if(u==w)rf++;else{cov++;if(t[u].c>t[w].c){ag++;if(ag<=3)cout<<"against: "<<u<<" "<<w<<"\n";}else if(t[u].c==t[w].c)eq++;g<<u<<" "<<w<<"\n";}}}}
 cout<<"tapes "<<m<<", covered by itself "<<rf<<", without root "<<nr<<"; covered pairs of different tapes "<<cov<<", against the order "<<ag<<", of the same value "<<eq<<"\n";}
