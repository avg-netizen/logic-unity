"""Point 1 of cover-order. M+ = 0, atoms e_u (u an expression of M), K on top, sums w^x + r in normal form.
Map T+ into canonical sources: 0 -> <empty move>; e_u -> <s,s,[J(I u).w^E]>; K -> the same twice over the empty move; w^x+r -> <T x, T r, [empty.w]>.
Test: tree of the first embedded in the tree of the second => first <= second; all sources canonical. Controls: E = 1, E = 2; K once."""
import sys, os, random
from functools import cmp_to_key
here=os.path.dirname(os.path.abspath(__file__)); sys.dont_write_bytecode=True
sys.path[:0]=[here+'/../../paper-read/scratch', here+'/../../swap-order/scratch']
import defs as D, circle as Q
from defs import S,O,ONE,om,M,R,memo,cmpE,ev,canon,sh,emb,digits,add
EXP={'1':ONE,'2':((),2,()),'w':om(ONE),'w^w':om(om(ONE))}
one=lambda x,e: M(S,S,[x],digits(1,0,((S,e),)))
E0=M(S,S,[],[])
@memo
def J(t):                                            # terms over c,g,h,f -> sources; read at stage 0, as in Lean J n t at n = 0 (g raises)
    return J_(0,t)
@memo
def J_(n,t):
    if t=='c': return E0
    if t[0]=='g': return R(J_(n+1,t[1]))
    if t[0]=='f': return M(J_(n,t[1]),J_(n,t[2]),[J_(n,t[3])],(0,1))
    a,b=J_(n,t[1]),J_(n,t[2])
    if cmpE(ev(a,n),ev(b,n))<0: a,b=b,a
    return M(S,S,[a,b],(0,1))
def mkT(E,Ktwice=True):
    @memo
    def T(a):
        if a=='0': return E0
        if a=='K': return one(one(E0,E),E) if Ktwice else one(E0,E)
        if a[0]=='e': return one(J(Q.I(a[1])),E)
        return M(T(a[1]),T(a[2]),[E0],(0,1))
    return T
@memo
def cm(a,b):
    if a==b: return 0
    if a=='0': return -1
    if b=='0': return 1
    if a[0]!='w' and b[0]!='w':
        if 'K' in (a,b): return 1 if a=='K' else -1
        return Q.cx(a[1],b[1])
    ex=lambda a:a[1] if a[0]=='w' else a
    rs=lambda a:a[2] if a[0]=='w' else '0'
    return cm(ex(a),ex(b)) or cm(rs(a),rs(b))
def w(x,r):
    if r=='0' and x!='0' and x[0]!='w': return None
    lead=r[1] if r[0]=='w' else r
    return ('w',x,r) if r=='0' or cm(lead,x)<=0 else None
def main(rounds,seed):
    MAPS={k:mkT(EXP[k]) for k in EXP}; MAPS['w, K once']=mkT(EXP['w'],False)
    cnt={k:[0,0] for k in MAPS}; bad={}; n=c=0
    for r in range(rounds):
        rng=random.Random(seed+r); pool=[]
        for d in (1,2):
            pool=list(dict.fromkeys(pool+[u for u in (Q.rm(rng,d,pool) for _ in range(60)) if len(str(Q.I(u)))<260]))
        at=['0','K']+[('e',u) for u in rng.sample(pool,min(18,len(pool)))]
        B=at[:]
        for _ in range(260):
            a=w(rng.choice(B),rng.choice(B))
            if a and len(str(a))<1500: B.append(a)
        B=list(dict.fromkeys(B)); rng.shuffle(B); B=B[:90]+at
        for k,T in MAPS.items():
            I=[sh(T(a)) for a in B]
            if k=='w':
                n+=len(B); c+=sum(canon(T(a))==T(a) for a in B)
            for i,a in enumerate(B):
                for j,b in enumerate(B):
                    if emb(I[i],I[j]):
                        cnt[k][0]+=1
                        if cm(a,b)>0: cnt[k][1]+=1; bad.setdefault(k,(a,b))
    print('sources',n,'canonical',c)
    for k in cnt: print('exponent',k,'embedded',cnt[k][0],'false',cnt[k][1],flush=True)
    for k in bad: print('  first false',k,str(bad[k])[:300])
if __name__=='__main__': main(int(sys.argv[1]),int(sys.argv[2]))
