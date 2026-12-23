#define NOMAIN
#include "one.cpp"
int main(int c,char**v){ L=atoi(v[1]); P p=parse(getenv("START")); p.resize(8); int shown=0; VAR=0; set<string> seen; mt19937 rng(1); for(long st=0;st<3000000&&shown<8;st++){ int cc=casev(p); if(!cc||p.size()<6){p=parse(getenv("START"));p.resize(8);continue;} T t=mk(p); P q=nxt(p,cc); if(t.v&&seen.insert(t.s).second){ T u=mk(q); printf("case %d %s -> %s emb %d\n",cc,t.s.c_str(),u.s.c_str(),(int)emb(t,u)); shown++; } if(rng()%10==0)q.resize(q.size()-1-rng()%min<int>(5,q.size()-5)); p=q; } }
