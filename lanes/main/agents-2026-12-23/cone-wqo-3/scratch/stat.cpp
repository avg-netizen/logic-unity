#define NOMAIN
#include "one.cpp"
int main(int c,char**v){ L=atoi(v[1]); long N=atol(v[2]); mt19937 rng(atoi(v[3])); int cut=atoi(v[4]); int mn=atoi(v[5]); P start=getenv("START")?parse(getenv("START")):fam(L); P p=start; map<string,long> cnt; map<string,string> ex; auto kn=[&](const T&t,int i)->string{ if(i<3)return "root"; int k=t.kd[i]; if(k==0)return "R"; if(k==1){int z=t.pt[i]; string s= z<3?"?":t.kd[z]==3?"N^":t.kd[z]==0?"Nr":t.kd[z]==1?"Nn":t.kd[z]==2?"Ns":t.kd[z]==4?"Nf":"?"; return s;} return k==2?"S":k==3?"K":k==4?"F":"V";};
 for(long st=0;st<N;st++){ int cc=casev(p); if(cc==0||(int)p.size()<mn){p=start;continue;} T t=mk(p); 
  auto add=[&](string k){ if(!cnt[k]++||t.s.size()<ex[k].size())ex[k]=t.s; };
  for(int i=3;i<=t.n;i++){ int z=t.pt[i]; add("child "+kn(t,z)+" > "+kn(t,i)); for(int j=z+1;j<i;j++)if(t.pt[j]<z){ add("jump "+kn(t,i)+" over "+kn(t,j)+" to "+kn(t,z)); 
     // z in the chain of pt[j]?
     int y=z; while(y>t.pt[j])y=t.pt[y]; add(y==t.pt[j]?"jumped row refers to an ancestor":"jumped row refers elsewhere"); } }
  if((int)rng()%100<cut)p.resize(p.size()-1-rng()%min<int>(6,p.size()-6)); else p=nxt(p,cc);} for(auto&x:cnt)printf("%-40s %ld  %s\n",x.first.c_str(),x.second,ex[x.first].substr(0,130).c_str()); }
