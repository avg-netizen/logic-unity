from walk import *
import collections,sys
L=int(sys.argv[1]) if len(sys.argv)>1 else 5
S=set(walk(L))
def par(P):
    g=[None]
    for w in kind(P).split():
        g.append((w[0],)+tuple(map(int,w[1:].split(','))) if len(w)>1 else (w,))
    return g
def ptk(g,n):
    k=g[n]
    return n-1 if k[0] in 'BV' else 2 if k[0]=='R' else k[-1]
thr=collections.Counter(); exc=collections.Counter(); typ=collections.Counter(); ex={}
for P in S:
    g=par(P); n=len(P)
    # reference types: kind of row -> kind of referenced row (z entry), for the last row
    k=g[n]
    if len(k)>1:
        t=(k[0],)+tuple(g[a][0] for a in k[1:])
        typ[t]+=1; ex.setdefault(t,kind(P))
    # thru chain
    q=n;l=0
    while g[q][0] in 'NS': q=g[q][-1]; l+=1
    thr[l,g[q][0]]+=1
    # exceptions of the stack law for the last row's references
    if k[0] in 'NS':
        a=k[-1]
        e=[(i,ptk(g,i),a-ptk(g,i)) for i in range(a+1,n) if ptk(g,i)<a]
        exc[len(e)]+=1
        if e: ex.setdefault(('exc',len(e)),kind(P))
print(thr);print(typ);print(exc)
for k,v in ex.items(): print(k,v)
