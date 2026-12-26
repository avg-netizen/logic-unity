# Further tests for NOTE.md.
#   python3 nested2.py toobig n K    top L, claimed to have the size of top F: must fail
#   python3 nested2.py above N       n = 2, top F; on level 0 one more constructor above (or below) all th_0: f or F
#   python3 nested2.py unary N       only unary constructors: nested three times, bound w^(w^(w^w))
import sys, random
from nested import *
import nested
def toobig(n,K):
    s=Sys(n,"L"); S=Sys(n,"F").size(); e=Emb(s); prev=None; bad=no=0; ex=None
    N=notations(K,n,S)
    for x in N:
        try: t=e.e(0,x)
        except NoTerm: no+=1; continue
        if prev and s.cmp(prev[1],t)>=0: bad+=1; ex=ex or (show(prev[0]),show(x))
        prev=(x,t)
    print("CONTROL top L n=%d claimed %s: notations %d, order wrong %d, no term %d"%(n,show(S),len(N),bad,no),ex or "")
def phi(Y,y):
    """the value of w^Y at y + 1: E_0(w^Y*(y+1)), counted on from the last epsilon-number <= y of a higher class (exponent >= Y + Omega)"""
    x=y; keep=Z
    while x!=Z and PL[OL[x][0][0]][0]=='w': x=PL[OL[x][0][0]][1]
    if x!=Z: keep=mkO(tuple((p,m) for p,m in OL[PL[OL[x][0][0]][2]] if cmpO(lg(p),add(Y,Om(1)))>=0))
    return EP(0,add(keep,mul(om(Y),add(y,n1))))
class Mix(Sys):
    """('g',0,x,y): one more constructor of level 0, kind 'f' (x = y) or 'F', above or below all th_0"""
    def __init__(s,kind,above): super().__init__(2,"F"); s.kind=kind; s.above=above; s.z=EP(1,Om(2))
    def args(s,t): return (t[2],t[3]) if t[0]=='g' else super().args(t)
    def cmp(s,p,q):
        if p!=q and 'g' in (p[0],q[0]) and p[0]!='at' and q[0]!='at' and s.lev(p)==s.lev(q)==0:
            r=s.memo.get((p,q))
            if r is None:
                if p[0]==q[0]: c=s.cmp(p[2],q[2]) or s.cmp(p[3],q[3])
                else: c=(1 if p[0]=='g' else -1)*(1 if s.above else -1)
                if c<0: r=-1 if all(s.cmp(x,q)<0 for x in s.args(p)) else 1
                else: r=1 if all(s.cmp(x,p)<0 for x in s.args(q)) else -1
                s.memo[p,q]=r; s.memo[q,p]=-r
            return r
        return super().cmp(p,q)
    def val(s,t):
        if t[0]!='g' and not (t[0]=='th' and not s.above): return super().val(t)
        if t not in s.vm:
            O2=mul(Om(1),Om(1))
            if t[0]=='th':
                k=functools.reduce(lambda a,b:a if cmpO(a,b)>=0 else b,[s.val(x) for x in s.args(t)])
                s.vm[t]=phi(O2,k) if s.lev(t[2])==0 else nxt(0,add(mul(O2,Om(1)),s.val(t[2])),k)
            else:
                x,y=s.val(t[2]),s.val(t[3])
                if s.above: s.vm[t]=phi(s.z if s.kind=='f' else add(s.z,mul(Om(1),x)),y)
                else: s.vm[t]=om(add(y,n1)) if s.kind=='f' else mul(om(om(x)),add(y,nat(2)))
        return s.vm[t]
    def size(s):
        if not s.above: return super().size()
        return EP(0,om(add(s.z,Om(1) if s.kind=='f' else mul(Om(1),Om(1)))))
def above(N):
    for ab in (True,False):
        for kind in "fF":
            s=Mix(kind,ab); rnd=random.Random(5); P=[('at',0),('at',1)]
            for _ in range(8*N):
                r=rnd.random(); x,y=rnd.choice(P),rnd.choice(P)
                if len(P)<40 or r<.35: t=('th',0,x)
                elif r<.65:
                    c=s.cmp(x,y)
                    if not c: continue
                    t=('c',1,x,y) if c<0 else ('c',1,y,x)
                else:
                    if s.lev(x) or s.lev(y): continue
                    c=s.cmp(x,y)
                    if kind=='f': t=('g',0,x,x)
                    elif c: t=('g',0,x,y) if c<0 else ('g',0,y,x)
                    else: continue
                if len(repr(t))<1500: P.append(t)
                if len(P)>N: break
            Q=sorted(set(P),key=functools.cmp_to_key(s.cmp)); bad=[(a,b) for a,b in zip(Q,Q[1:]) if cmpO(s.val(a),s.val(b))>=0]
            big=[t for t in Q if s.lev(t)==0 and cmpO(s.val(t),s.size())>=0]
            print("n=2 top F, on level 0 also %s %s th_0: size %s; terms %d (%d of them with the new one), order wrong %d, too large %d"%(kind,"above" if ab else "below",show(s.size()),len(Q),sum("'g'" in repr(t) for t in Q),len(bad),len(big)),bad[:1])
class Un(Sys):
    """n = 3, top: f unary, ('c',2,x,x)"""
    def __init__(s): super().__init__(3,"F")
    def val(s,t):
        if t[0]=='at': return nat(t[1])
        if t not in s.vm: s.vm[t]=s.v(t)
        return s.vm[t]
    def v(s,t):
        def head(q,c,l):
            k=0
            while s.lev(q)==l and q[0]==c: q=q[2]; k+=1
            return q,k
        if t[1]==1:                                # th_1(f^k x)
            x,k=head(t[2],'c',2); return add(mul(Om(1),om(nat(k))),mul(om(om(nat(k))),add(s.val(x),n1)))
        if t[1]==0:                                # th_0(q), q of level 1: Omega*l + r -> w^(w^l)*(r+1)
            if s.lev(t[2])==0: return add(s.val(t[2]),nat(2))
            v=s.val(t[2]); l,r=divrem(v,Om(1)); return mul(om(om(l)),add(r,n1))
        return Z
def unary(N):
    s=Un(); S=om(om(om(om(n1)))); by=[[('at',0),('at',1)]]; T=list(by[0]); rnd=random.Random(1)
    while len(T)<N:
        x=rnd.choice(T); c=rnd.randrange(3)
        if s.lev(x)<=c+0 or (c<2 and s.lev(x)==c+1): T.append(('c',2,x,x) if c==2 else ('th',c,x))
    Q=[t for t in sorted(set(T),key=functools.cmp_to_key(s.cmp)) if s.lev(t)<2]
    bad=[(a,b) for a,b in zip(Q,Q[1:]) if cmpO(s.val(a),s.val(b))>=0]
    big=[t for t in Q if s.lev(t)==0 and cmpO(s.val(t),S)>=0]
    print("unary, n=3: bound",show(S),"terms",len(Q),"order wrong",len(bad),"too large",len(big),bad[:1])
if __name__=="__main__":
    a=sys.argv[1]
    if a=="toobig": toobig(int(sys.argv[2]),int(sys.argv[3]))
    elif a=="above": above(int(sys.argv[2]))
    else: unary(int(sys.argv[2]))
