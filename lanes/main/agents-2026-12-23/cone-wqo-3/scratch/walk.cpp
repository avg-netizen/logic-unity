// the truncated walk from a chain base: every state with its case; prefix tree with the next rows in decreasing order
#include "base.h"
int main(int c,char**v){ L=atoi(v[1]); int mode=atoi(v[2]); P p=getenv("START")?parse(getenv("START")):fam(L); if((int)p.size()>L)p.resize(L); long st=0; map<string,vector<string>> ch; 
 for(;;){ int cc=casev(p); st++; string s; for(size_t i=0;i<p.size();i++){string w=shp(p[i],i+1); auto&x=ch[s]; if(x.empty()||x.back()!=w){ if(find(x.begin(),x.end(),w)!=x.end())printf("REP %s | %s\n",s.c_str(),w.c_str()); x.push_back(w);} s+=w+" ";} if(mode==1)printf("%d %s\n",cc,s.c_str()); if(cc==0)break; p=nxt(p,cc);} 
 fprintf(stderr,"steps %ld\n",st); if(mode==2)for(auto&x:ch)if(x.second.size()>1){printf("%s:",x.first.c_str()); for(auto&w:x.second)printf(" %s",w.c_str()); puts("");} }
