# LD + crit laws only (no agreement relation): finite model with a cycle of nontrivial elements?
import sys,itertools,time
from pysat.solvers import Solver
from pysat.card import CardEnc
def run(n,c,p,fix,to):
    A=range(n);K=range(c+1);cnt=[0]
    def nv(): cnt[0]+=1; return cnt[0]
    op={(a,b,r):nv() for a in A for b in A for r in A}
    act={(a,g,v):nv() for a in A for g in K for v in K}
    cr={(a,g):nv() for a in A for g in K}
    cl=[]
    def one(vs):
        cl.append(list(vs))
        for x,y in itertools.combinations(vs,2): cl.append([-x,-y])
    for a in A:
        for b in A: one([op[a,b,r] for r in A])
        for g in K: one([act[a,g,v] for v in K])
        one([cr[a,g] for g in K]); cl.append([act[a,c,c]])
        for g in K:
            for k in K:
                if fix and k>g: cl.append([-cr[a,k],act[a,g,g]])
                if k<=g<c: cl.append([-cr[a,k]]+[act[a,g,v] for v in K if v>g])
        for b in A:
            for r in A:
                for g in K:
                    for v in K: cl.append([-op[a,b,r],-cr[b,g],-act[a,g,v],cr[r,v]])
            for d in A:
                for bd in A:
                    for ab in A:
                        for ad in A:
                            for r in A:
                                cl.append([-op[b,d,bd],-op[a,b,ab],-op[a,d,ad],-op[ab,ad,r],op[a,bd,r]])
    for i in range(p):
        cl.append([-cr[i,c]]); cl.append([op[i,b,(i+1)%p] for b in A])
    from threading import Timer
    s=Solver('glucose4',bootstrap_with=cl)
    t=Timer(to,lambda: s.interrupt()); t.start()
    r=s.solve_limited(expect_interrupt=True); t.cancel()
    if r:
        m=set(x for x in s.get_model() if x>0)
        return dict(crit=[next(g for g in K if cr[a,g] in m) for a in A],act=[[next(v for v in K if act[a,g,v] in m) for g in K] for a in A],op=[[next(r for r in A if op[a,b,r] in m) for b in A] for a in A])
    return r
fix=int(sys.argv[1])
for n in range(int(sys.argv[5]) if len(sys.argv)>5 else 2,int(sys.argv[2])+1):
    for c in range(2,int(sys.argv[3])+1):
        for p in range(2,min(n,8)+1):
            t=time.time(); r=run(n,c,p,fix,int(sys.argv[4])); print(n,c,p,'unsat' if r is False else r,round(time.time()-t,1),flush=True)
            if r: sys.exit()
