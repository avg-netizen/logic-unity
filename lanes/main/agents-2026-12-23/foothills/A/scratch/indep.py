# For each law left out: is there a finite model of the others with a cycle of nontrivial elements under right application?
import sys, itertools, time
from z3 import *
LAWS=['ld','act_lt','lt_act','act_top','crit_op','op_left','op_right','coherent','agree_crit']
def search(drop,n,c,p,to):
    """n elements, critical points 0..c, c = top; cycle x0..x_{p-1}"""
    s=SolverFor('QF_FD'); s.set('timeout',to*1000)
    A=range(n); K=range(c+1)
    def fn(name,dom,rng):
        T={}
        for d in dom:
            T[d]=[Bool(f'{name}_{d}_{v}') for v in rng]
            s.add(PbEq([(b,1) for b in T[d]],1))
        return T
    op=fn('op',list(itertools.product(A,A)),A)
    act=fn('act',list(itertools.product(A,K)),K)
    cr=fn('cr',[(a,) for a in A],K); cr={a:cr[(a,)] for a in A}
    E={(g,a,b):Bool(f'E_{g}_{a}_{b}') for g in K for a in A for b in A}
    # the equivalence relation laws always hold
    for g in K:
        for a in A:
            s.add(E[g,a,a])
            for b in A:
                s.add(E[g,a,b]==E[g,b,a])
                if g: s.add(Implies(E[g,a,b],E[g-1,a,b]))
                for d in A: s.add(Implies(And(E[g,a,b],E[g,b,d]),E[g,a,d]))
    on=lambda l: l!=drop
    if on('ld'):
        for a,b,d in itertools.product(A,A,A):
            for bd,ab,ad in itertools.product(A,A,A):
                for r in A:
                    s.add(Implies(And(op[b,d][bd],op[a,b][ab],op[a,d][ad],op[ab,ad][r]),op[a,bd][r]))
    for a in A:
        for g in K:
            if on('act_lt'): s.add(Implies(Or([cr[a][v] for v in K if v>g]),act[a,g][g]))
            if on('lt_act') and g<c: s.add(Implies(Or([cr[a][v] for v in K if v<=g]),Or([act[a,g][v] for v in K if v>g])))
        if on('act_top'): s.add(act[a,c][c])
        for b in A:
            if on('crit_op'):
                for r in A:
                    for g in K:
                        for v in K: s.add(Implies(And(op[a,b][r],cr[b][g],act[a,g][v]),cr[r][v]))
            if on('coherent'):
                for g in K:
                    for r in A: s.add(Implies(And(Or([cr[a][v] for v in K if v>=g]),op[a,b][r]),E[g,r,b]))
            if on('agree_crit'):
                for g in K:
                    for v in range(g): s.add(Implies(And(E[g,a,b],cr[a][v]),cr[b][v]))
            for d in A:
                for g in K:
                    for r in A:
                        for t in A:
                            if on('op_left'): s.add(Implies(And(E[g,a,b],op[a,d][r],op[b,d][t]),E[g,r,t]))
                            if on('op_right'):
                                for v in K: s.add(Implies(And(E[g,b,d],act[a,g][v],op[a,b][r],op[a,d][t]),E[v,r,t]))
    # cycle on elements 0..p-1
    for i in range(p):
        s.add(Not(cr[i][c]))
        s.add(Or([op[i,b][(i+1)%p] for b in A]))
    r=s.check()
    if r==sat:
        m=s.model(); g=lambda T:[v for v,b in enumerate(T) if is_true(m.eval(b,True))][0]
        return 'MODEL',dict(crit=[g(cr[a]) for a in A],act=[[g(act[a,k]) for k in K] for a in A],
             op=[[g(op[a,b]) for b in A] for a in A],
             agree=[[[int(is_true(m.eval(E[k,a,b],True))) for b in A] for a in A] for k in K])
    return str(r),None
if __name__=='__main__':
    nmax=int(sys.argv[1]); cmax=int(sys.argv[2]); to=int(sys.argv[3])
    for d in sys.argv[4:] or LAWS+['none']:
        t0=time.time(); log=[]; found=False
        for n in range(1,nmax+1):
            for c in range(1,cmax+1):
                for p in range(1,min(n,5)+1):
                    r,m=search(d,n,c,p,to)
                    if r=='MODEL': print(d,'n',n,'c',c,'p',p,m,flush=True); found=True; break
                    if r!='unsat': log.append((n,c,p,r))
                if found: break
            if found: break
        if not found: print(d,'none up to n',nmax,'c',cmax,'undecided',log,round(time.time()-t0),'s',flush=True)
