import random,collections; from sim import *
rng=random.Random(11); got=collections.Counter()
def go(name,t,steps,cap):
    X=rd(t)
    for k in range(steps):
        c=B.case(t)
        if c=='zero': return
        m=rng.choice((1,1,2)); t2=call(t,m)
        if len(t2[0])>cap: return
        Y=answer(t,X,m)
        if Y is None or nm(rd(t2))!=nm(Y):
            R=rd(t2); i=next((i for i,(a,b) in enumerate(zip(R,Y or ())) if a[:2]!=b[:2]),None)
            if i is None: got[(name,'length' if Y else 'undefined')]+=1; return
            C=X[-1];p=piv(C); src=X[p-1+i-(len(X)-1)] if i>=len(X)-1 else None
            kind='short row completed' if len(R[i][1])<2*R[i][0] else 'other'
            got[(name,kind)]+=1
            if got[(name,kind)]==1: print(name,kind,'after',k,'rows',len(t[0]),'control',shX((C,)),'row',i+1,'Qi',shX((R[i],)),'outside',shX(Y[i:i+2]),'source',shX((src,)) if src else '')
            return
        t,X=t2,Y
for _ in range(150):
    for n,s in(('D',DD),('p_start',B.P_START),('p_init',B.P_INIT)): go(n,s,400,110)
print(dict(got))
