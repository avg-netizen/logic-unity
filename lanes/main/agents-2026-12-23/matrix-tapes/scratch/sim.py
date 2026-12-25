"""Does the outside operation simulate Qi's calls?  X is a diagram with the points of the tape T.  One Qi call T -> T' is answered by calls of X
(rule 2/3: delete; rule 4: E(X,1) cut to the length of T, then E(.,2^m-1); rule 5: E(X,1) cut to the length of T').  Compared: points and steps, marks ignored."""
import random,collections; from iblp import *
nm=lambda X:tuple(r[:2] for r in X)
def answer(T_,X,m):
    c=B.case(T_)
    if c in('del','successor'): return X[:-1]
    if c=='M': Y=expandX(X,1); return Y and Y[:len(call(T_)[0])]
    Y=expandX(X,1)
    if Y is None: return None
    Y=Y[:len(X)]; Z_=expandX(Y,2**(m)-1 if m else 0) if m else Y[:-1]
    return Z_
def run(t,rng,steps,cap,stat,ex):
    X=rd(t)
    for k in range(steps):
        c=B.case(t)
        if c=='zero': stat['end']+=1; return
        m=rng.choice((1,1,2)); t2=call(t,m)
        if len(t2[0])>cap: stat['long']+=1; return
        Y=answer(t,X,m)
        ok=Y is not None and nm(rd(t2))==nm(Y); marks=any(r[2] for r in X)
        stat[(c,'marks' if marks else 'plain','same' if ok else 'differs')]+=1
        if not ok:
            e=ex.setdefault((c,marks),[]); e.append((len(t[0]),k,sh(t),shX(X[3:]),sh(t2),shX(Y[3:]) if Y else None)); return
        t,X=t2,Y
if __name__=='__main__':
    rng=random.Random(5)
    starts=[('C8',C8),('D',DD),('p_BO',B.P_BO),('p_init',B.P_INIT),('fig17',B.P_FIG17),('p_start',B.P_START)]
    for name,s in starts:
        stat=collections.Counter(); ex={}
        for _ in range(60): run(s,rng,150,60,stat,ex)
        print('==',name,dict(stat))
        for k,v in ex.items():
            x=min(v); print('  shortest difference',k,'rows',x[0],'after',x[1],'calls\n    T ',x[2][:300],'\n    X ',x[3][:300],'\n    T2',x[4][:420],'\n    X2',(x[5] or 'undefined')[:420])
    # all valid tapes with 5 rows
    stat=collections.Counter(); ex={}
    import itertools
    Z=[B.ZERO]
    for i in (3,4,5):
        Z=[(t[0]+(p+(i,i+1),),t[1]+(l,)) for t in Z for k in range(1,i) for p in itertools.combinations(range(i),k) for l in ([(k+2)//2] if k%2 else ([1] if k==2 else [(k+2)//2-1,(k+2)//2]))]
    for t in Z: run(t,rng,40,40,stat,ex)
    print('== five rows',len(Z),dict(stat))
    for k,v in ex.items():
        x=min(v,key=lambda x:(x[1],x[0])); print('  first difference',k,'after',x[1],'calls\n    T ',x[2][:300],'\n    X ',x[3][:300],'\n    T2',x[4][:300],'\n    X2',(x[5] or 'undefined')[:300])
