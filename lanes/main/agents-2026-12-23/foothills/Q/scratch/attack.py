"""the checks against wrong automata: change one transition or one accepting state of a proved automaton. If the language changes, the checks must fail,
since the order of the ranks is unique. And the proved orders against known formulas on random large elements."""
import sys,io,random,contextlib,collections; sys.path[:0]=['.','automatic']
import numpy as np, proveorder as P, importlib
def prove(name):
    sys.argv=['x',f'automatic/{name}.py','--seconds','100']
    with contextlib.redirect_stdout(io.StringIO()): H=P.main()
    S=P.System(importlib.import_module(name)); return S,H
r=random.Random(3)
F={'lex2':lambda a,b:(a,b),'lex3':lambda a,b,c:(a,b,c),'hydra_low':lambda a,b,c:(a,b,c),'sum':lambda a,b:a+b,'balls':lambda a,b:(a,b),'half':lambda x:x.bit_length(),'parity':lambda a,b:((a+1)//2,b+(a%2==0 and a>0)),'nim2':lambda a,b:a+b,'evens':lambda a,b:(a,b)}
for name in ['lex2','half','sum','parity','balls','nim2','evens','lex3','hydra_low','sequences_normal','cantor4','two_loops']:
    S,H=prove(name)
    if H is None: print(name,'not proved'); continue
    s=S.s; V2=P.combine(P.lift(S.V,s,2,[0]),P.lift(S.V,s,2,[1]),P.AND); same=caught=missed=0; why=collections.Counter()
    for _ in range(120):
        T=H.T.copy(); acc=H.acc.copy(); q=r.randrange(len(H))
        if r.random()<.3: acc[q]^=True
        else: T[q,r.randrange(s*s)]=r.randrange(len(H))
        # closed under padding again: accept by what padding leads to is part of the format, so keep only changes that respect it
        if any(acc[q]!=acc[T[q,0]] for q in range(len(H))): continue
        G=P.D(T,acc)
        if P.witness([P.combine(G,H,lambda a,b:a!=b),V2],s,2) is None: same+=1; continue
        e=P.exact(S,G)
        if e is None: missed+=1
        else: caught+=1; why[e[0].split(':')[0].split(',')[0]]+=1
    line=f'{name}: {len(H)} states; changed automata caught {caught}, MISSED {missed}, same language {same}; '+', '.join(f'{k} {n}' for k,n in why.items())
    if name in F:
        bad=0
        def enc(t): L=max(x.bit_length() for x in t); return [sum((x>>j&1)<<(S.n-1-i) for i,x in enumerate(t)) for j in range(L)]
        for _ in range(3000):
            u=[r.randrange(2**r.randint(1,30)) for _ in range(S.n)]; v=[x if r.random()<.5 else r.randrange(2**r.randint(1,30)) for x in u]; v=[max(0,x+r.choice((0,0,1,-1))) for x in v]
            a,b=enc(u),enc(v); L=max(len(a),len(b)); a+=[0]*(L-len(a)); b+=[0]*(L-len(b))
            bad+=H.has([x*s+y for x,y in zip(a,b)])!=(F[name](*u)<=F[name](*v))
        line+=f'; against the formula on 3000 pairs up to 2^30: {bad} wrong'
    print(line,flush=True)
# descent: orders that satisfy "total, transitive" but have an infinite descent
S,_=prove('nim2')
L=[P.Lin([int(i==j) for j in range(2)],0) for i in range(2)]
class M1: 
    VARS=1
    step=staticmethod(lambda x,y:y+1==x)
S=P.System(M1); print('x>=y on N has a descent:',P.descent(S,(L[0]>=L[1]).A)[0],'; x<=y has none:',not P.descent(S,(L[0]<=L[1]).A)[0])
class M2:
    LETTERS=2
    RULES=[('0','')]
S=P.System(M2)
lex=P.build(0,lambda q,a:q if q else (0 if a//3==a%3 else 1 if a//3<a%3 else 2),lambda q:q<2,9)
print('alphabetical order of words has a descent (1 > 01 > 001 > ...):',P.descent(S,lex)[0])
