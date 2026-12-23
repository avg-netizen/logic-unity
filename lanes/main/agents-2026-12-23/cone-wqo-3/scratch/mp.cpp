#define NOMAIN
#include "one.cpp"
int main(int c,char**v){ L=40; P p=parse(v[1]); printf("case %d\n",casev(p)); P q=nxt(p,casev(p)); T t=mk(q); puts(t.s.c_str()); VAR=0; printf("emb %d\n",(int)emb(mk(p),t)); }
