"""Families P_n = E(G(...G(S,S)...)) of labelled patterns of order 2, from one random branching context G.
Points in the order of the tree; pop = how many entries a point takes from the stack of its parent for <=_1 ('r',k) or keep only j lowest ('a',j).
Asks for each family: is some P_i covered by P_j, i<j? Usage: families.py SEED COUNT"""
import random,sys,time
sys.setrecursionlimit(100000)
def ctx(rng,holes,size):
    # ordered tree as list of (parent, label, pop); holes = list of parents, each with a position after which point
    n=rng.randint(1,size)
    pts=[(-1 if i==0 else rng.randint(0,i-1),rng.randint(0,1),rng.choice([('r',0),('r',0),('r',1),('r',2),('a',0),('a',1),('a',2)])) for i in range(n)]
    return pts,[rng.randint(0,n-1) for _ in range(holes)]
def build(E,G,S,n):
    # returns nested tree: (label,pop,children)
    def inst(c,subs):
        pts,hs=c
        ch=[[] for _ in pts]
        for i,(p,_,_) in enumerate(pts):
            if p>=0: ch[p].append(('p',i))
        for h,s in zip(hs,subs): ch[h].insert(len(ch[h])//2,('t',s))
        def mk(i): return (pts[i][1],pts[i][2],[mk(k) if t=='p' else k for t,k in ch[i]])
        return mk(0)
    t=inst(S,[])
    for _ in range(n): t=inst(G,[t]*len(G[1]))
    return inst(E,[t])
def flat(t):
    lab=[];anc1=[];anc2=[]
    def go(t,a1,st):
        l,(k,v),ch=t
        s=st[:max(0,len(st)-v)] if k=='r' else st[:v]
        i=len(lab);lab.append(l);anc1.append(frozenset(a1));anc2.append(frozenset(s))
        for c in ch: go(c,a1+[i],s+[i])
    go(t,[],[])
    return lab,anc1,anc2
class Out(Exception): pass
def covers(P,Q,limit=200000):
    """backtracking: strictly increasing map keeping labels, <=1, <=2"""
    n,m=len(P[0]),len(Q[0]); f=[0]*n; cnt=0; dead=set()
    last=[max([j for j in range(n) if i in P[1][j]],default=i) for i in range(n)]
    def go(i,lo):
        nonlocal cnt
        if i==n: return True
        cnt+=1
        if cnt>limit: raise Out
        key=(i,lo,tuple(f[k] for k in range(i) if last[k]>=i))
        if key in dead: return False
        for y in range(lo,m-(n-i)+1):
            if P[0][i]==Q[0][y] and all(f[a] in Q[1][y] for a in P[1][i]) and all(f[a] in Q[2][y] for a in P[2][i]):
                f[i]=y
                if go(i+1,y+1): return True
        dead.add(key); return False
    return go(0,0)
def rank(P):
    n=len(P[0]); r=[1]*n
    for i in reversed(range(n)):
        ch=[j for j in range(n) if P[2][j] and max(P[2][j])==i]
        v=sorted((r[j] for j in ch),reverse=True)
        r[i]=1 if not v else (v[0]+1 if len(v)>1 and v[0]==v[1] else v[0])
    return max(r)
if __name__=='__main__':
    rng=random.Random(int(sys.argv[1])); N=int(sys.argv[2]); t0=time.time()
    first={}; und=0; bad=0; hi=0
    for k in range(N):
        E=ctx(rng,1,4); G=ctx(rng,2,3); S=ctx(rng,0,3)
        Ps=[flat(build(E,G,S,n)) for n in range(1,5)]
        if rank(Ps[3])>rank(Ps[1]): hi+=1
        res=None; un=False
        for j in range(1,4):
            for i in range(j):
                try:
                    if covers(Ps[i],Ps[j]): res=(i+1,j+1); break
                except Out: un=True
            if res: break
        if res: first[res]=first.get(res,0)+1
        elif un: und+=1
        else: bad+=1; print('NO COVERING among n=1..4',E,G,S)
    print('families',N,'rank grows in',hi,'first covering (i,j):',first,'undecided',und,'none',bad,'s',round(time.time()-t0,1))
