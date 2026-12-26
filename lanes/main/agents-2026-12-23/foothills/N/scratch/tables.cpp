// Pass tables, search for certificates of endless runs (see tables.py). Forest = word of letters 8*height+kind.
// usage: tables start-size max-size copies cap maxkind P1 P2 P3 [shard shards]   (Pi = bit mask of kinds a leaf of kind i passes)
#include <cstdio>
#include <cstdlib>
#include <string>
#include <vector>
#include <unordered_map>
#include <functional>
using namespace std; typedef string W;
static int P[8];
static inline int H(char c){return (unsigned char)c>>3;} static inline int K(char c){return c&7;}
static bool step(const W&w,int k,size_t M,W&o){ int n=w.size()-1,h=H(w[n]),i=K(w[n]);
  if(i==0){ if(h==0){o.assign(w,0,n);return true;} int p=n-1; while(H(w[p])>=h)p--; if(n+(size_t)k*(n-p)>M)return false; o.assign(w,0,n); for(int c=0;c<k;c++)o.append(w,p,n-p); return true;}
  int c=h,p=n-1; while(c>0){ while(H(w[p])>=c)p--; if(!(P[i]>>K(w[p])&1))break; c--; }
  int q=n-1; while(q>=0&&H(w[q])>=c)q--; int L=n-1-q; if(n+(size_t)k*(L+1)>M)return false;
  o.assign(w,0,n); int d=0,r=h+1-c; for(int t=0;t<k;t++){ o.push_back((char)(8*(h+d)+i-1)); d+=r; for(int u=q+1;u<n;u++)o.push_back((char)(w[u]+8*d)); if(h+d>28)return false; } return true;}
struct Emb{ const W&a;const W&b; vector<signed char> ms,mc; vector<int> ea,eb;
  Emb(const W&a,const W&b):a(a),b(b){} static void ends(const W&w,vector<int>&e){int n=w.size();e.resize(n);for(int i=0;i<n;i++){int j=i+1;while(j<n&&H(w[j])>H(w[i]))j++;e[i]=j;}}
  // siblings list starting at i ending before I (same height)
  bool sib(int i,int I,int j,int J){ if(i==I)return true; while(i<I){ if(I-i>J-j)return false; while(j<J&&!(K(a[i])==K(b[j])&&con(K(a[i]),i+1,ea[i],j+1,eb[j])))j=eb[j]; if(j>=J)return false; i=ea[i]; j=eb[j]; } return true;}
  bool con(int q,int i,int I,int j,int J){ if(i==I)return true; if(I-i>J-j)return false; int id=i*(int)b.size()+j; if(mc[id]>=0)return mc[id]; bool r=sib(i,I,j,J); if(!r)for(int u=j;u<J&&!r;u=eb[u])if(K(b[u])==q&&con(q,i,I,u+1,eb[u]))r=true; mc[id]=r; return r;}
  bool go(){ ends(a,ea);ends(b,eb); mc.assign((a.size()+1)*(b.size()+1),-1); return sib(0,a.size(),0,b.size()); } };
static string show(const W&w){string s;int h=0;for(size_t i=0;i<w.size();i++){int g=H(w[i]);if(i){if(g>h)s+='(';for(;h>g;h--)s+=')';}s+=char('0'+K(w[i]));h=g;}for(;h>0;h--)s+=')';return s;}
int main(int c,char**v){ int n=atoi(v[1]);size_t M=atoi(v[2]);int kk=atoi(v[3]);size_t cap=atol(v[4]);int mk=atoi(v[5]);P[1]=atoi(v[6]);P[2]=atoi(v[7]);P[3]=atoi(v[8]);int sh=c>9?atoi(v[9]):0,ss=c>10?atoi(v[10]):1;
  long starts=0,cert=0,capped=0,seen=0,idx=0; W w;
  function<void()> rec=[&](){ if((int)w.size()==n){ if(idx++%ss!=sh)return; starts++;
      unordered_map<W,W> par; vector<W> todo; par[w]=W(); todo.push_back(w); W o; bool f=false; int ca[8]={0}; for(char x:w)ca[K(x)]++;
      while(!todo.empty()&&!f){ if(par.size()>=cap){capped++;break;} W y=todo.back();todo.pop_back(); if(y.empty())continue;
        for(int k=0;k<=kk;k++){ if(!step(y,k,M,o))continue; if(!par.emplace(o,y).second)continue; todo.push_back(o);
          if(o.size()>=w.size()){int cb[8]={0};for(char x:o)cb[K(x)]++;bool ok=true;for(int q=0;q<8;q++)if(cb[q]<ca[q])ok=false; if(ok){Emb e(w,o); if(e.go()){f=true;break;}}} } }
      seen+=par.size(); if(f){ cert++; if(cert<=4){ vector<W> ch; W z=o; while(!(z==w)){ch.push_back(z);z=par[z];} printf("CERT %s",show(w).c_str()); for(int u=(int)ch.size()-1,t=0;u>=0&&t<14;u--,t++)printf(" -> %s",show(ch[u]).c_str()); printf(" [%zu steps]\n",ch.size()); fflush(stdout);} } return; }
    int m=w.empty()?0:H(w.back())+1; for(int h=0;h<=m;h++)for(int q=0;q<=mk;q++){w.push_back((char)(8*h+q));rec();w.pop_back();} };
  rec(); printf("P1=%d P2=%d P3=%d size %d max %zu copies<=%d: starts %ld certificates %ld capped %ld forests seen %ld\n",P[1],P[2],P[3],n,M,kk,starts,cert,capped,seen); }
