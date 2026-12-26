"""tests of the checks in provetree.py: (1) 150 random changes of the automaton and every change of an accepting state, (2) comparison with the formula, (3) orders with an infinite descent"""
import sys,os,io,contextlib,copy,itertools
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..')); import provetree as P
def prove(f):
    sys.argv=['x',f]; o=io.StringIO()
    with contextlib.redirect_stdout(o): r=P.main()
    return r
def vec(t):                                                # element -> c_0, c_1, ...
    v=[]
    while t: v.append(P.size(t[2])); t=t[1]
    while v and v[-1]==0: v.pop()
    return v[::-1]
def leq(x,y): u,v=vec(x),vec(y); return (len(u),u)<=(len(v),v)
def run(M,t): return 0 if t is None else M.T[t[0]][run(M,t[1])][run(M,t[2])]
D=os.path.join(os.path.dirname(os.path.abspath(__file__)),'../trees/')
for name in('hydra2.py','multiset.py'):
    S,H=prove(D+name); xs=P.trees(S.V,8); bad=sum(H.acc[run(H,P.pair(x,y))]!=leq(x,y) for x in xs for y in xs); print(name,len(xs)**2,'pairs against the formula, wrong:',bad,flush=True)
    from collections import Counter
    res=Counter(); same=0
    base=S.rel(H)[1]
    def equal(H1): return P.empty(P.product([(H,(0,1)),(S.rel(H1)[0],(0,1))],2,S.L,lambda v:v[0]!=v[1]))
    import random; random.seed(3); N=int(sys.argv[1]) if len(sys.argv)>1 and sys.argv[1].isdigit() else 150
    allc=[(a,l,r,q) for a in H.T if any(a) for l in range(H.n) for r in range(H.n) if 1 not in(l,r) for q in range(1,H.n) if q!=H.T[a][l][r]]
    for a,l,r,q in random.sample(allc,N):
        T=copy.deepcopy(H.T); T[a][l][r]=q; H1=P.A(T,H.acc,2,S.L); why,_=P.checks(S,H1); e=equal(H1); res[why or 'PASSED']+=1; same+=(why is None)!=e
    for q in range(2,H.n):
        ac=H.acc[:]; ac[q]=not ac[q]; H1=P.A(H.T,ac,2,S.L); why,_=P.checks(S,H1); res[why or 'PASSED']+=1; same+=(why is None)!=equal(H1)
    print('  changes:',dict(res),'; verdict differs from "same order":',same,flush=True)
# orders with infinite descent, on the same elements (spines of numbers)
S,_=prove(D+'hydra2.py')
def order(sp):
    """sp(old,x): comparison of the deeper spine, comparison of the numbers here"""
    def d(a,l,r):
        c=lambda q:'=' if q==P.NIL else q[0]
        n=None
        if r==P.NIL: n=c(l) if a==(1,1) else '>' if a==(1,0) else '<'
        n=n if n else '='
        return n,sp('=' if l==P.NIL else l[1],'=' if r==P.NIL else r[0])
    return P.minimize(P.explore(d,lambda q:q==P.NIL or q[1] in '<=',2,1)[0])
sw={'<':'>','>':'<','=':'='}
for n,sp,want in(('deepest place first (the right order)',lambda o,x:o if o!='=' else x,False),('first place first: (1), (0,1), (0,0,1), ...',lambda o,x:x if x!='=' else o,True),
    ('right order reversed',lambda o,x:o if o!='=' else sw[x],True),('only the numbers at even/odd ... : first place, then nothing',lambda o,x:x,False)):
    H,N=S.rel(order(sp)); tot=P.empty(P.product([(N,(0,1)),(N,(1,0))],2,1,all)); print(n,': total',tot,', infinite descent',P.descent(S,N)[0],', expected',want)
