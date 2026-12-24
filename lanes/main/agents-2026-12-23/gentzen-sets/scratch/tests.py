# tests.py seed number: random derivations with set cuts; every claim of the step lemma at every step. Optional third argument: a deliberate error, the test must fail
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from sets import *
import sets
class R:
    def t(s,n,b=0):
        r=random.random()
        if n==0 or r<.4: return random.choice([Z,('f',random.randrange(3)),('f',random.randrange(3))]+[('b',i) for i in range(b)]*2)
        if r<.7: return S(s.t(n-1,b))
        return (random.choice('+*'),s.t(n-1,b),s.t(n-1,b))
    def X(s,n,b=0,j=0,fr_=True):
        r=random.random()
        if n==0 or r<.5: return random.choice(([('F',random.randrange(3))] if fr_ else [EMP])+[('B',i) for i in range(j)]*3)
        return ('C',s.f(n-1,b+1,j,'impred' in sets.MODE,fr_))
    def f(s,n,b=0,j=0,sq=True,fr_=True):
        if n<=0 or random.random()<.2:
            if random.random()<.65: return (random.choice('en'),s.t(1,b),s.X(n,b,j,fr_))
            return (random.choice('=!'),s.t(1,b),s.t(1,b))
        k=random.choice('&|AEQP' if sq else '&|AE')
        if k in '&|': return (k,s.f(n-1,b,j,sq,fr_),s.f(n-1,b,j,sq,fr_))
        return (k,s.f(n-1,b+(k in 'AE'),j+(k in 'QP'),sq,fr_))
    def setc(s):
        X=('C',s.f(random.randrange(3),1,0,False,False)); return ev((),X)
    def pf(s,A):                # derivation of A, not A
        k=A[0]; B=neg(A)
        if k in '=!': return N('ax',0,A[1],A[2],Z,Z)
        if k in '|EPn' and k!='n': return s.pf(B)
        if k in 'en':
            X=A[2]
            if X[0]=='C' and random.random()<.5: return N('mem',A[1],X[1],N('nmem',A[1],X[1],s.pf(inst(A[1],X[1]))))
            return N('K',('=',A[1],A[1]),N('ax',1,Z,A[1],Z,Z),N('axs',A[1],A[1],X))
        if k=='&': return N('and',A[1],A[2],N('or',0,B[1],B[2],s.pf(A[1])),N('or',1,B[1],B[2],s.pf(A[2])))
        a=next(i for i in random.sample(range(4),4)+list(range(4,99)) if (('f' if k=='A' else 'F'),i) not in fv(A))
        if k=='A': t=('f',a); return N('all',A[1],a,N('ex',B[1],t,s.pf(inst(t,A[1]))))
        X=('F',a); return N('allS',A[1],a,N('exS',B[1],X,s.pf(instS(X,A[1]))))
    def inst_cut(s,n):          # for all X F(X) from its identity, against the instance {x : A}
        F=s.f(n,0,1); X=s.X(2); Q=('Q',F)
        return N('K',Q,s.pf(Q),N('exS',neg(F),X,s.pf(instS(X,F))))
    def comp_cut(s):            # comprehension for A, against a use of it
        A=s.f(2,1,0,False); X=('C',A); a=3; t=('f',a); x=('e',('b',0),('B',0)); iff=('A',('&',('|',neg(x),A),('|',neg(A),x)))
        At=inst(t,A); m=('e',t,X); nm=neg(m)
        body=N('and',('|',nm,At),('|',neg(At),m),N('or',0,nm,At,N('or',1,nm,At,N('nmem',t,A,s.pf(At)))),N('or',0,neg(At),m,N('or',1,neg(At),m,N('mem',t,A,s.pf(At)))))
        d=N('exS',iff,X,N('all',instS(X,iff)[1],a,body)); assert ('P',iff) in need(d)
        return N('K',('P',iff),d,random.choice([s.pf(('P',iff)),N('allS',neg(iff),5,s.d(2))]))
    def d(s,n):
        r=random.random()
        if n==0 or r<.05: return N('ax',random.randrange(12),*[s.t(1) for _ in range(4)]) if random.random()<.5 else N('axs',s.t(1),s.t(1),s.X(2))
        if r<.13: return s.pf(s.f(2))
        if r<.17: return N('or',random.randrange(2),s.f(1),s.f(1),s.d(n-1))
        if r<.22: return N('and',s.f(1),s.f(1),s.d(n-1),s.d(n-1))
        if r<.26: return N('ex',s.f(1,1),s.t(1),s.d(n-1))
        if r<.31: return N('exS',s.f(1,0,1),s.X(2),s.d(n-1))
        if r<.35: return N('all',s.f(1,1),random.randrange(4),s.d(n-1))
        if r<.40: return N('allS',s.f(1,0,1),random.randrange(4),s.d(n-1))
        if r<.44: t=s.t(1); A=s.f(1,1,0,False); return N(random.choice(['mem','nmem']),t,A,s.d(n-1))
        if r<.54: return s.inst_cut(random.randrange(3))
        if r<.60: return s.comp_cut()
        if r<.68: C=s.f(2); return N('K',C,s.pf(C),s.pf(C))
        if r<.86:
            d0=s.d(n-1); M=sorted(need(d0)); C=random.choice(M) if M else s.f(1)
            # a cut on a formula of the end sequent; the other side brings it in through quantifiers with other instances
            if C[0]=='Q': X=s.X(2); d1=N('exS',neg(C)[1],X,random.choice([s.pf(instS(X,C[1])),s.d(n-1)]))
            elif C[0]=='P': a=random.randrange(6); d1=N('allS',neg(C)[1],a,random.choice([s.pf(instS(('F',a),C[1])),s.d(n-1)]))
            else: d1=random.choice([s.pf(C),s.d(n-1)])
            return N('K',C,d0,d1)
        F=s.f(random.randrange(3),1)
        if random.random()<.5: return N('ind',F,random.randrange(4),s.t(2),s.d(n-1),s.d(n-1))
        a=4; t=('f',a); return N('ind',F,a,s.t(2),s.d(n-1),N('K',('Q',('!',Z,Z)),s.pf(inst(t,F)),s.pf(inst(S(t),F))))
def size(T): 
    return 1+sum(size(x) for x in T if isinstance(x,N))
def leaves(T): return [T] if T[0]=='sL' else [] if T[0] in('sI','sJ') else leaves(T[1]) if T[0] in('sR','sE') else leaves(T[2])+leaves(T[3])
def eig(T):                     # the variable of the rule for all that is the last rule of T
    if T[0]=='sL': return ('f' if T[1][0]=='all' else 'F',T[1][2]) if T[1][0] in('all','allS') else None
    if T[0] in('sR','sE'): return eig(T[1])
    if T[0]!='sK': return None
    g=hdr(T[2]); return eig(T[2]) if not(g[0]<3 and g[1]==T[1]) else eig(T[3])
if __name__=='__main__':
    random.seed(int(sys.argv[1])); rnd=R(); coll=grow=0; cnt={}; steps=big=ders=setcut=setcutE=nest=0; hs={}
    if len(sys.argv)>3: sets.MODE.add(sys.argv[3])
    while ders<int(sys.argv[2]):
        d=rnd.d(3)
        if not der(d) or size(d)>4000: continue
        ders+=1; hs[dh(d)]=hs.get(dh(d),0)+1
        p=()
        for i in range(3): p=upd(p,('f',i),random.randrange(3)); p=upd(p,('F',i),rnd.setc())
        if random.random()<.5: T=start(d,p)
        else:
            T=N('sL',d,p)
            for _ in range(random.randrange(dh(d)+2)): T=N('sR',T)
        todo=[T]; b=0
        while todo and b<150:
            T=todo.pop(random.randrange(len(todo)) if random.random()<.5 else -1)
            if len(repr(tO(T)))>200000: big+=1; continue
            k,out=step(T,rnd); b+=1; steps+=1; cnt[k]=cnt.get(k,0)+1
            U=T
            while U[0] in('sR','sE'): U=U[1]
            if hdr(U)[0]==4 and U[0]=='sK' and U[1][0] in 'QP' and hdr(U[2])[0]<3 and hdr(U[2])[1]==U[1] and hdr(U[3])[0]<3 and hdr(U[3])[1]==neg(U[1]):
                setcut+=1; setcutE+=T[0]=='sE'
                x=hdr(U[2] if U[1][0]=='P' else U[3])[2]; nest+=x!=EMP and any(c in repr(x[1]) for c in ("'e'","'n'"))
            if k==1 and hdr(T)[1][0] in 'AQ':
                a=eig(T)
                if a and len({dict(l[2]).get(a) for l in leaves(T)})>1: coll+=1
            todo+=out
        if len(N.tab)>3000000: N.tab.clear(); [f.cache_clear() for f in (nf,neg,sub,fv,lc,sh,fr,cp,cmp,onf,need,der,dO,dh,ev,Sub,InS,tO,upper,th,lower,tn,hdr)]
    print('derivations',ders,'by set height',dict(sorted(hs.items())),'; steps',steps,'by kind',dict(sorted(cnt.items())),'; skipped as too large',big)
    print('critical cuts on a set quantifier seen',setcut,'; directly under sE',setcutE,'; with a set term that contains membership',nest,'; steps for all whose variable has several values in the tree',coll)
