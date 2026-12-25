import itertools; from iblp import *
print('D as a tape: valid',B.is_blp(DD),shX(rd(DD)))
def rows_at(i):
    for k in range(1,i):
        for pre in itertools.combinations(range(i),k):
            s=pre+(i,i+1); n=len(s)
            if n<3: continue
            for l in ([n//2] if n%2 else ([1] if n==4 else [n//2-1,n//2])): yield s,l
c=dict(tapes=0,qi=0,ib=0,qi_only=0,trunc=0,same=0,same1=0,comp=0,compsame=0); ex=None
Z=[B.ZERO]
for i in (3,4,5):
    Y=[]
    for t in Z:
        for s,l in rows_at(i):
            q=(t[0]+(s,),t[1]+(l,)); Y.append(q); c['tapes']+=1
            u=B.copied(q); X=rd(q); w=copy1(X)
            if u: c['qi']+=1
            if w: c['ib']+=1
            if u and not w: c['qi_only']+=1
            if u and w:
                v=rd(u); w=w[:-1]
                if tuple(x[:2] for x in w[:len(v)])==tuple(x[:2] for x in v): c['trunc']+=1
                if len(w)==len(v): c['same']+=1; c['same1']+= l==1
            if B.suitable(q,i):
                c['comp']+=1; f,_=native(X[:-1],X[-1],i); g=B.fullcomp(q,i)
                if tuple(x[:2] for x in rd(g)[i-1:])==tuple(x[:2] for x in f): c['compsame']+=1
                elif ex is None: ex=(B.show(q),shX(f),shX(rd(g)[i-1:]))
    Z=Y
print(c,ex)
print('Qi, run of D:'); p=DD
for _ in range(9):
    print(' ',B.case(p)[:3],sh(p)[:260]); p=call(p)
    if p is None: break
print('iBLP, D[m]:')
for m in range(0,4): print(' ',m,shX(expandX(rd(DD),m))[:700])
