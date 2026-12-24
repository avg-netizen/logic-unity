# examples.py: derivations made by hand; the reduction is run along one branch until an axiom or the cap (a computation)
import sys
from tests import *
random.seed(5); rnd=R()
A_=lambda F:('A',F); n_=neg; b0=('b',0); b1=('b',1); B0=('B',0)
def axs(s,t,X):                 # derivation of  s not in X, t in X  from the axiom, for t the same term as s
    return N('K',('=',s,s),N('ax',1,Z,s,Z,Z),N('axs',s,s,X))
def run(name,d,p=(),cap=4000,show=3):
    assert der(d),name; T=start(d,p); print('\n==',name,'| end sequent',[*map(fm,sorted(InS(T)))],'| set height',dh(d)); c={}; i=0; mr=0; big=0; first=[]
    while i<cap:
        k,out=step(T,rnd); c[k]=c.get(k,0)+1; i+=1
        x=T
        while x[0]=='sK' or x[0] in('sR','sE'):
            if x[0]=='sK': mr=max(mr,fr(x[1]) if not sh(x[1]) else 0); x=x[2]
            else: x=x[1]
        if k in(1,2): first.append((i,k,fm(hdr(T)[1]),dt(hdr(T)[2]) if k==2 else ''))
        if k==0: print('  axiom',fm(hdr(T)[1]),'after',i,'steps'); break
        T=out[0] if len(out)==1 else out[random.randrange(len(out))]
        if len(repr(tO(T)))>400000: big=1; break
    else: print('  cap reached after',i,'steps')
    if big: print('  stopped after',i,'steps: ordinal too large to print')
    print('  kinds',dict(sorted(c.items())),'| largest finite rank of a cut on the leftmost path',mr)
    for f in first[:show]: print('   step',f[0],'| rule for',f[2][:150],'| witness',f[3][:300])
def tm(t):
    k=t[0]
    return str(t[1]) if k=='c' else 'a%d'%t[1] if k=='f' else 'x%d'%t[1] if k=='b' else 'S'+tm(t[1]) if k=='S' else '(%s%s%s)'%(tm(t[1]),k,tm(t[2]))
def st(X): return 'Y%d'%X[1] if X[0]=='F' else 'X%d'%X[1] if X[0]=='B' else '{'+fm(X[1])+'}'
def fm(A):
    k=A[0]
    if k in '=!': return tm(A[1])+('=' if k=='=' else '≠')+tm(A[2])
    if k in 'en': return tm(A[1])+('∈' if k=='e' else '∉')+st(A[2])
    if k in '&|': return '(%s%s%s)'%(fm(A[1]),'∧' if k=='&' else '∨',fm(A[2]))
    return {'A':'∀x','E':'∃x','Q':'∀X','P':'∃X'}[k]+' '+fm(A[1])
def dt(w): return str(w) if isinstance(w,int) else st(w)
if __name__=='__main__':
    # 1. nested assignments: B(n) = "some set has n as a member", by induction; the step names { x : some y in Y has x = Sy }
    G=('e',('b',0),B0); F=('P',G); a=('f',0); Y=('F',0)
    base=N('exS',('e',Z,B0),('C',('=',b0,b0)),N('mem',Z,('=',b0,b0),N('ax',1,Z,Z,Z,Z)))
    J=('E',('&',('e',b0,Y),('=',b1,S(b0)))); Ja=inst(S(a),J)
    inner=N('and',('e',a,Y),('=',S(a),S(a)),axs(a,a,Y),N('ax',1,Z,S(a),Z,Z))
    stp=N('allS',('n',a,B0),0,N('exS',('e',S(a),B0),('C',J),N('mem',S(a),J,N('ex',Ja[1],a,inner))))
    ind=lambda t:N('ind',F,0,t,base,stp)
    assert need(ind(S(S(Z))))==frozenset([('P',('e',S(S(Z)),B0))]),[*map(fm,need(ind(S(S(Z)))))]
    for n in (1,2,3,4): run('nested sets by induction, n = %d'%n,ind(('c',n)))
    # 2. the same, cut against its negation derived from an identity: the rank ω+0 cut meets the nested set terms
    for n in (1,2,3):
        C=nf(inst(('c',n),F)); d=N('K',inst(('c',n),F),ind(('c',n)),rnd.pf(inst(('c',n),F))); run('the same after a further cut, n = %d'%n,d)
    # 3. full induction for sets, instantiated: from "0 in X, X closed under S, so t in X" for all X, with X := { x : some y has y+y = x or S(y+y) = x }
    D=('E',('|',('=',('+',b0,b0),b1),('=',S(('+',b0,b0)),b1))); X=('F',1); t=S(S(Z)); a=('f',2)
    hyp=lambda W:(('n',Z,W),('E',('&',('e',b0,W),('n',S(b0),W))))
    H=lambda W:('|',hyp(W)[0],('|',hyp(W)[1],('e',t,W)))
    stepd=N('ex',hyp(X)[1][1],a,N('and',('e',a,X),('n',S(a),X),axs(a,a,X),axs(S(a),S(a),X)))
    ii=N('ind',('e',b0,X),2,t,axs(Z,Z,X),stepd)
    q=N('or',1,hyp(X)[0],('|',hyp(X)[1],('e',t,X)),N('or',0,hyp(X)[1],('e',t,X),N('or',1,hyp(X)[1],('e',t,X),N('or',0,hyp(X)[0],('|',hyp(X)[1],('e',t,X)),ii))))
    left=N('allS',H(B0),1,q); QH=('Q',H(B0)); W=('C',D)
    print([*map(fm,need(left))]); assert need(left)==frozenset([QH])
    d=N('K',QH,left,N('exS',neg(H(B0)),W,rnd.pf(H(W)))); run('induction axiom for sets at {x : ∃y (y+y = x or S(y+y) = x)}',d,cap=3000)
    # 4. an arithmetical cut formula whose rank is raised by the assignment
    Y=('F',0); c0=('e',Z,Y); left=N('allS',('|',n_(('e',Z,B0)),('e',Z,B0)),0,N('or',0,n_(c0),c0,N('or',1,n_(c0),c0,N('K',c0,axs(Z,Z,Y),axs(Z,Z,Y)))))
    V=EMP
    for _ in range(6): V=('C',('E',('&',('e',b0,V),('!',b0,b1))))
    QQ=('Q',('|',n_(('e',Z,B0)),('e',Z,B0))); d=N('K',QQ,left,N('exS',neg(QQ[1]),V,rnd.pf(instS(V,QQ[1]))))
    print('\nfinite rank of the cut formula 0 ∈ Y in the derivation:',fr(c0),'; under Y := the set term:',fr(ev(((('F',0),V),),c0)),'; set height of both:',sh(c0),sh(ev(((('F',0),V),),c0)))
    run('cut on 0 ∈ Y, with a set term of rank %d for Y'%fr(V[1]),d,cap=3000)
