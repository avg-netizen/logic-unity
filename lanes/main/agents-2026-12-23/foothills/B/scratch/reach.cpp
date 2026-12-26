// States: end parts of words at a "last visit". Move: last letter a -> b<a, choose an end part t (<=k letters <=b),
// go on with (t b)(t b)..., stop at any letter > 0. An end part of a state can do no more than the state. Looks for a cycle.
#include <bits/stdc++.h>
using namespace std; typedef string S;
int q,k; size_t L; unordered_map<S,int> col; 
vector<S> nxt(const S&w){ vector<S> r; if(w.size()>1) r.push_back(w.substr(1));
  char a=w.back(); S u=w.substr(0,w.size()-1);
  for(char b='0';b<a;b++){ int c=0; 
    for(int i=u.size();;i--){ // t=u[i..]
      S t=u.substr(i)+b; S x=u+b;
      for(size_t m=0;m<L;m++){ x+=t[m%t.size()]; if(x.back()=='0')continue;
        // keep the last k+1 blocks, at most L letters
        int z=0; int s=x.size(); while(s>0){ if(x[s-1]=='0'){ if(z==k)break; z++;} s--; }
        S y=x.substr(s); if(y.size()>L) continue; r.push_back(y);} 
      if(i==0)break; if(u[i-1]<=b){ if(c==k)break; c++; } } }
  return r;}
int main(int n,char**v){ q=atoi(v[1]);k=atoi(v[2]);L=atoi(v[3]);
  struct F{S w;vector<S> e;size_t i;}; long cnt=0;
  vector<S> all{""}; for(size_t p=0;p<all.size();p++) if(all[p].size()<L) for(int c=0;c<q;c++) all.push_back(all[p]+char('0'+c));
  for(auto&w0:all){ if(w0.empty()||w0.back()=='0'||col.count(w0))continue; vector<F> st; st.push_back({w0,nxt(w0),0}); col[w0]=1;
    while(!st.empty()){ F&f=st.back(); if(f.i==f.e.size()){col[f.w]=2;cnt++;st.pop_back();continue;}
      S y=f.e[f.i++]; if(y.empty()||y.back()=='0')continue; auto it=col.find(y);
      if(it==col.end()){col[y]=1; st.push_back({y,nxt(y),0});}
      else if(it->second==1){ printf("CYCLE q=%d k=%d L=%zu:",q,k,L); bool on=false; for(auto&g:st){ if(g.w==y)on=true; if(on)printf(" %s",g.w.c_str()); } printf(" %s\n",y.c_str()); return 0; } } }
  printf("q=%d k=%d L=%zu: %ld states, no cycle\n",q,k,L,cnt); }
