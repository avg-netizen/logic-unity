"""provetree.py FILE: like proveorder.py, but the elements are binary trees and the automata read trees from the leaves to the root.
It looks for a tree automaton that reads "rank x <= rank y" and checks exactly, for all elements: total, transitive, every step goes down, nothing left
out, no infinite descent. PROVED is a proof if you trust this program; the guesses only serve to find the automaton.
FILE defines  valid(a,l,r) and step(a,b,l,r): states of a tree with letter(s) at the root and the states l, r of the two parts (NIL for no part; return None if
hopeless), and ok(q), good(q): which states count. A tree is None or (letter,left,right), letters 1..LETTERS (default 1), 0 = nothing there. Optional: order(a,b,l,r) and right(q), a candidate for the order."""
import sys,itertools,argparse,importlib.util,time
from collections import defaultdict
NIL='nil'
class A:
    """deterministic automaton from the leaves up; state 0 = nothing there, state 1 = hopeless; T[letters][l][r]"""
    def __init__(s,T,acc,k,L): s.T=T; s.acc=acc; s.k=k; s.L=L; s.n=len(acc)
def letters(L,k): return list(itertools.product(range(L+1),repeat=k))
def explore(delta,acc,k,L):
    """all states that occur; delta(letters,l,r) with state names, start NIL"""
    pos={NIL:0,None:1}; names=[NIL,None]; T=defaultdict(dict); ls=letters(L,k); done=0
    while done<len(names):
        i=done; done+=1
        for j in range(i+1):
            for l,r in {(i,j),(j,i)}:
                for a in ls:
                    if not any(a): q=NIL if l==r==0 else None
                    else: q=None if 1 in(l,r) else delta(a,names[l],names[r])
                    if q not in pos: pos[q]=len(names); names.append(q)
                    T[a][l,r]=pos[q]
        assert len(names)<4000,'too many states'
    n=len(names); return A({a:[[T[a][l,r] for r in range(n)] for l in range(n)] for a in ls},[bool(q is not None and acc(q)) for q in names],k,L),names
def minimize(M):
    n=M.n; ls=list(M.T); c=[1 if x else 0 for x in M.acc]; c[0]+=2                    # nothing stays apart
    while 1:
        sig=[]
        for q in range(n): sig.append((c[q],)+tuple(c[M.T[a][q][r]] for a in ls for r in range(n))+tuple(c[M.T[a][l][q]] for a in ls for l in range(n)))
        ids={}; new=[ids.setdefault(x,len(ids)) for x in sig]
        if len(ids)==len(set(c)): break
        c=new
    # rename: 0 = nothing, 1 = class of hopeless
    order=[c[0],c[1]]+[x for x in dict.fromkeys(c) if x not in(c[0],c[1])]; pos={x:i for i,x in enumerate(order)}; rep={}
    for q in range(n): rep.setdefault(pos[c[q]],q)
    m=len(order); return A({a:[[pos[c[M.T[a][rep[l]][rep[r]]]] for r in range(m)] for l in range(m)] for a in ls},[M.acc[rep[i]] for i in range(m)],M.k,M.L)
def product(parts,k,L,acc):
    """parts: [(automaton, tracks)]; explores the joint states and gives the automaton"""
    def d(a,l,r):
        l=[0]*len(parts) if l==NIL else l; r=[0]*len(parts) if r==NIL else r
        return tuple(M.T[tuple(a[t] for t in tr)][x][y] for (M,tr),x,y in zip(parts,l,r))
    return explore(d,lambda q:acc([M.acc[0] for M,_ in parts] if q==NIL else [M.acc[x] for (M,_),x in zip(parts,q)]),k,L)[0]
def empty(M): return not any(M.acc)
class System:
    def __init__(s,M):
        L=s.L=getattr(M,'LETTERS',1); s.M=M
        s.V=minimize(explore(lambda a,l,r:None if a[0]==0 and (l,r)!=(NIL,NIL) else M.valid(a[0],l,r),lambda q:M.ok(q),1,L)[0]); V=s.V
        R=minimize(explore(lambda a,l,r:M.step(*a,l,r),lambda q:M.good(q),2,L)[0])
        s.R=minimize(product([(V,(0,)),(V,(1,)),(R,(0,1))],2,L,all))
        s.live=live(s.R)
    def rel(s,H):
        V=s.V; f=lambda g:minimize(product([(V,(0,)),(V,(1,)),(H,(0,1))],2,s.L,g)); return f(all),f(lambda v:v[0] and v[1] and not v[2])
def live(M):
    ok={q for q in range(M.n) if M.acc[q]}
    while 1:
        new={x for T in M.T.values() for l in range(M.n) for r in range(M.n) if T[l][r] in ok for x in(l,r)}-ok
        if not new: return ok
        ok|=new
# ---- the five checks
def left_out(S,H,N):
    """(d): states (state of N on (x,z), set of pairs (state of R on (x,y), state of H on (z,y)))"""
    R=S.R; L=S.L; ys=range(L+1); lr,lh=S.live,live(H)
    def close(Q):                                          # parts with y only
        Q=set(Q)
        while 1:
            new={(R.T[0,b][p[0]][q[0]],H.T[0,b][p[1]][q[1]]) for b in ys if b for p in Q for q in Q}-Q; new={c for c in new if c[0] in lr and c[1] in lh}
            if not new: return frozenset(Q)
            Q|=new
    start=close({(0,0)})
    def d(a,l,r):
        x,z=a; l=(0,start) if l==NIL else l; r=(0,start) if r==NIL else r; n=N.T[x,z][l[0]][r[0]]
        if n==1: return None
        return n,frozenset(c for b in ys for p in l[1] for q in r[1] for c in[(R.T[x,b][p[0]][q[0]],H.T[z,b][p[1]][q[1]])] if c[0] in lr and c[1] in lh)
    M,names=explore(d,lambda q:q!=NIL and N.acc[q[0]] and not any(R.acc[p] and H.acc[h] for p,h in q[1]),2,L); return empty(M),M.n
def descent(S,N):
    """(e): is there an infinite sequence with N(x_i,x_{i+1})? Limit tree alpha, shells D_0, D_1, ..., x_{j+1} = alpha on D_j, x_j = nothing outside D_j. At a place of
    shell j: p = state for later pairs, c = state for (x_j,x_{j+1}), o = state for (x_{j-1},x_j). Greatest set of labels, each shell finite."""
    T=N.T; ls=range(S.L+1); lv=live(N); steps=[(T[al,al],T[a,al],T[0,a]) for al in ls for a in ls]
    def comb(W):
        out=set(); W=list(W); by=defaultdict(list)
        for w in W: by[w].append(w)
        for tp,tc,to in steps:
            for u in W:
                Pp,Pq,Pc,Po=tp[u[0]],tp[u[1]],tc[u[2]],to[u[3]]
                for v in W:
                    p=Pp[v[0]]
                    if p in lv and p==Pq[v[1]]:
                        c=Pc[v[2]]; o=Po[v[3]]
                        if c in lv: out.add((p,c,o))       # o may be hopeless only where nobody uses it
        return out
    same=lambda X:{(p,p,c,o) for p,c,o in X}; nxt=lambda X:{(p,c,o,0) for p,c,o in X}
    X=None
    # first: everything that finitely many levels allow
    n=N.n; X={(p,c,o) for p in lv for c in lv for o in range(n)}
    while 1:
        Y=set(); B=nxt(X)
        while 1:
            new=comb(B|same(Y))-Y
            if not new: break
            Y|=new
        if Y==X: break
        X=Y
    return any(N.acc[p] and N.acc[c] for p,c,o in X),len(X)
def checks(S,H0,show=None):
    H,N=S.rel(H0); L=S.L; info=[]
    if not empty(product([(N,(0,1)),(N,(1,0))],2,L,all)): return 'not total',H
    t=product([(H,(0,1)),(H,(1,2)),(N,(0,2))],3,L,all); info.append(t.n)
    if not empty(t): return 'not transitive',H
    if not empty(product([(S.R,(0,1)),(H,(0,1))],2,L,all)): return 'a step does not go down',H
    ok,n=left_out(S,H,N); info.append(n)
    if not ok: return 'something is left out',H
    bad,n=descent(S,N); info.append(n)
    if bad: return 'infinite descent',H
    if show is not None: show+=info
    return None,H
# ---- guesses: longest runs when a step may add only B nodes; for large B their order is taken from B = 1, ..., K as for polynomials
def size(t): return 0 if t is None else 1+size(t[1])+size(t[2])
def trees(V,m):
    """trees up to size m by state, hopeless parts left out"""
    lv=live(V); by=[[] for _ in range(m+1)]; by[0]=[(None,0)]
    for k in range(1,m+1):
        for i in range(k):
            for l,p in by[i]:
                for r,q in by[k-1-i]:
                    for a in range(1,V.L+1):
                        s=V.T[(a,)][p][q]
                        if s in lv: by[k].append(((a,l,r),s))
    return [t for k in range(m+1) for t,s in by[k] if V.acc[s]]
def successors(S,B):
    R=S.R; memo={}
    def gen(x,b):
        """parts y with at most b nodes where x has none, with their state"""
        if (x,b) in memo: return memo[x,b]
        out=[]
        if x is None:
            out.append((None,0,0))
            if b>0:
                for l,p,i in gen(None,b-1):
                    for r,q,j in gen(None,b-1-i):
                        for c in range(1,S.L+1):
                            s=R.T[0,c][p][q]
                            if s in S.live: out.append(((c,l,r),s,1+i+j))
        else:
            a,xl,xr=x; s=R.T[a,0][sum_state(R,xl)][sum_state(R,xr)]
            if s in S.live: out.append((None,s,0))
            for l,p,i in gen(xl,b):
                for r,q,j in gen(xr,b-i):
                    for c in range(1,S.L+1):
                        s=R.T[a,c][p][q]
                        if s in S.live: out.append(((c,l,r),s,i+j))
        memo[x,b]=out; return out
    def sum_state(R,x): return 0 if x is None else R.T[x[0],0][sum_state(R,x[1])][sum_state(R,x[2])]
    return lambda x:[y for y,s,_ in gen(x,B) if R.acc[s]]
def lengths(S,B,xs):
    suc=successors(S,B); val={}; sys.setrecursionlimit(100000); on=set()
    def go(x):
        if x in val: return val[x]
        if x in on: raise RecursionError('loop')
        on.add(x); v=max((go(y)+1 for y in suc(x)),default=0); on.discard(x); val[x]=v; return v
    return [go(x) for x in xs]
def sign(d):
    """sign for large B of a function with the values d (differences as for a polynomial); None if not clear"""
    top=0
    while any(d):
        if len(d)<2: return None
        if len(set(d))==1: return (d[0]>0)-(d[0]<0)
        d=[y-x for x,y in zip(d,d[1:])]
    return top
def pair(x,y):
    if x is None and y is None: return None
    a,xl,xr=x or (0,None,None); b,yl,yr=y or (0,None,None); return ((a,b),pair(xl,yl),pair(xr,yr))
def learn(samples,L):
    """smallest automaton in the greedy sense that agrees with the samples (merging states, parts in order of size)"""
    idx={None:0}; node=[None]
    def add(t):
        if t in idx: return idx[t]
        l,r=add(t[1]),add(t[2]); idx[t]=len(node); node.append((t[0],l,r)); return idx[t]
    lab={}
    for t,v in samples: lab[add(t)]=v
    sz=[0]*len(node)
    for i in range(1,len(node)): sz[i]=1+sz[node[i][1]]+sz[node[i][2]]
    par=list(range(len(node)))
    def find(p,x):
        while p[x]!=x: x=p[x]
        return x
    users=defaultdict(set)
    for i in range(1,len(node)): users[node[i][1]].add(i); users[node[i][2]].add(i)
    def merge(par,us,lb,x,y):
        par=dict(par) if not isinstance(par,list) else par[:]; us2={}; lb2=dict(lb); U=lambda q:us2.get(q,us[q] if q in us else set())
        todo=[(x,y)]
        while todo:
            x,y=todo.pop(); x,y=find(par,x),find(par,y)
            if x==y: continue
            if x>y: x,y=y,x
            if x in lb2 and y in lb2 and lb2[x]!=lb2[y]: return None
            if y in lb2: lb2[x]=lb2[y]
            par[y]=x; u=U(x)|U(y); us2[x]=u; sig={}
            for i in u:
                k=(node[i][0],find(par,node[i][1]),find(par,node[i][2]))
                if k in sig: todo.append((sig[k],i))
                else: sig[k]=i
        return par,us2,lb2
    red=[0]
    for x in sorted(range(1,len(node)),key=lambda i:(sz[i],i)):
        if find(par,x)!=x or x in red: continue
        for q in red[1:]:
            m=merge(par,users,lab,q,x)
            if m: par,us2,lab=m; users.update(us2); break
        else: red.append(x)
        red=list(dict.fromkeys(find(par,q) for q in red))
        if len(red)>60: return None
    T={}
    for i in range(1,len(node)): T[node[i][0],find(par,node[i][1]),find(par,node[i][2])]=find(par,i)
    return minimize(explore(lambda a,l,r:T.get((a,0 if l==NIL else l,0 if r==NIL else r)),lambda q:lab.get(0 if q==NIL else q,False),2,L)[0])
DONE='''PROVED. "rank x <= rank y" is read by a tree automaton with {} states. Checked exactly: total, transitive ({} joint states), every step goes down,
nothing left out ({}), no infinite descent ({} labels). So all runs end, and this is the order of the ranks.'''
def main():
    ap=argparse.ArgumentParser(); ap.add_argument('system'); ap.add_argument('--upto',type=int,default=6,help='largest size of the elements used for guesses'); ap.add_argument('--bounds',type=int,default=5); a=ap.parse_args()
    sp=importlib.util.spec_from_file_location('m',a.system); M=importlib.util.module_from_spec(sp); sp.loader.exec_module(M); S=System(M); t0=time.time()
    print(f'steps: {S.R.n} states, elements: {S.V.n} states',flush=True)
    if hasattr(M,'order'):                                 # a candidate of the user: no guess needed
        H=minimize(explore(lambda x,l,r:M.order(*x,l,r),lambda q:M.right(q),2,S.L)[0]); info=[]; why,H2=checks(S,H,info)
        print(f'candidate from the file ({H.n} states): {why or "all five checks passed"}  [{time.time()-t0:.0f} s]')
        if not why: print(DONE.format(H2.n,*info)); return S,H2
        return None
    for m in range(3,a.upto+1):
        xs=trees(S.V,m); sam=[]
        try: v=list(zip(*(lengths(S,B,xs) for B in range(1,a.bounds+1))))
        except RecursionError as e: print('NOT PROVED: runs without end or too long (',e,')'); return None
        for i,j in itertools.product(range(len(xs)),repeat=2):
            g=sign([p-q for p,q in zip(v[i],v[j])])
            if g is not None: sam.append((pair(xs[i],xs[j]),g<=0))
        H=learn(sam,S.L)
        if H is None: print(f'size {m}: {len(xs)} elements, no small automaton'); continue
        info=[]; why,H2=checks(S,H,info); print(f'size {m}: {len(xs)} elements, {len(sam)} pairs, automaton with {H.n} states: {why or "all five checks passed"}  [{time.time()-t0:.0f} s]',flush=True)
        if not why:
            print(DONE.format(H2.n,*info)); return S,H2
    print('NOT PROVED'); return None
if __name__=='__main__': main()
