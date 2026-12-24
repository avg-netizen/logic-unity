# classes2.py: the failures of pairs.py by the old names in D (addresses in V or the stem); a) for all V, b) only V whose rows after S all begin with 0,1,2 or are (3,4,j,j+1)/1
from pairs import *
U=valid_all(); T={}
def R(P):
    if P not in T: T[P]=rk(P)
    return T[P]
def sh(P): return 'S '+wr(P[3:]).replace('/1','') if len(P)>3 else 'S'
def blk(V): return all((r[:3]==(0,1,2) and len(r)<=6) or (len(r)==4 and r[:2]==(3,4)) for r,l in V[3:]) and len(V)>3
for name,ok in (('all V',lambda V:True),('V plain',blk)):
    G=collections.defaultdict(lambda: collections.defaultdict(list))
    for P in U:
        r=R(P)
        if r is None: continue
        for k in (1,2):
            V=P[:-k]
            if len(V)>=3 and ok(V) and R(V) is not None: G[key(P,k)][R(V)].append((r,V,P))
    C=collections.defaultdict(lambda:[0,0,None])
    for d in G:
        old=tuple(sorted({x for r,l in d for x in r if x>=0}-{0,1,2}))
        for v,l in G[d].items():
            if len(l)<2: continue
            c=C[old]; c[0]+=1
            if len({r for r,_,_ in l})>1:
                c[1]+=1
                l=sorted(l,key=lambda a:(len(a[1]),sum(len(x[0]) for x in a[1]),a[1]))
                a=l[0]; b=next(x for x in l if x[0]!=a[0])
                e=(len(a[1])+len(b[1])+2*len(d),sum(len(x[0]) for x in a[2]+b[2]),v,a,b,d)
                if c[2] is None or e[:2]<c[2][:2]: c[2]=e
    print('==',name)
    for old in sorted(C):
        c=C[old]; print(' old names above 2:',old,'| tested',c[0],'fail',c[1])
        if c[2]: _,_,v,a,b,d=c[2]; print('     rank V = %s: %s -> %s ;  %s -> %s'%(v,sh(a[2]),a[0],sh(b[2]),b[0]))
