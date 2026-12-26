# All natural orders on terms over finite constructor lists with given arities, growing in each argument.
# A comparison is a pattern (s, t, relative position of the two tuples). usage: tables.py 3 | tables.py 2 2
import sys, itertools
ars=list(map(int,sys.argv[1:]))
def pat(a,b):  # a=(s,tuple)
    pts=sorted(set(a[1])|set(b[1])); r={p:i for i,p in enumerate(pts)}
    return (a[0],tuple(r[x] for x in a[1]),b[0],tuple(r[x] for x in b[1]))
def neg(p): return (p[2],p[3],p[0],p[1])
N=sum(sorted(ars,reverse=True)[:1])*3
# clauses from triples of terms over at most N points: positions covering 0..n-1
import functools
pats=set(); tri=set()
def terms(n): return [(s,c) for s in range(len(ars)) for c in itertools.combinations(range(n),ars[s])]
K=max(ars)
T=terms(3*K if K<3 else 7)   # 7 points for arity 3: checked again afterwards on 9 points for the solutions
for a,b in itertools.permutations(T,2): pats.add(pat(a,b))
val={}
def ge(a,b): return a[0]==b[0] and a!=b and all(x<=y for x,y in zip(a[1],b[1]))
for a,b in itertools.permutations(T,2):
    p=pat(a,b)
    if ge(a,b): val[p]=True; val[neg(p)]=False
for a in T:
    for b in T:
        if a==b: continue
        for c in T:
            if c==a or c==b: continue
            # keep only normalised triples
            pts=sorted(set(a[1])|set(b[1])|set(c[1]))
            if pts!=list(range(len(pts))): continue
            tri.add((pat(a,b),pat(b,c),pat(a,c)))
tri=list(tri); idx={}
for i,t in enumerate(tri):
    for p in t: idx.setdefault(p,[]).append(i); idx.setdefault(neg(p),[]).append(i)
def setv(val,p,v):
    st=[(p,v)]
    while st:
        p,v=st.pop()
        if p in val:
            if val[p]!=v: return False
            continue
        val[p]=v; val[neg(p)]=not v
        for i in idx.get(p,[]):
            x,y,z=tri[i]; vx,vy,vz=val.get(x),val.get(y),val.get(z)
            if vx and vy:
                if vz is False: return False
                if vz is None: st.append((z,True))
            if vz is False:
                if vx and vy is None: st.append((y,False))
                if vy and vx is None: st.append((x,False))
    return True
base={}
for p,v in val.items():
    assert setv(base,p,v)
free=sorted(p for p in pats)
sols=[]
def rec(val):
    p=next((p for p in free if p not in val),None)
    if p is None: sols.append(val); return
    for v in (True,False):
        w=dict(val)
        if setv(w,p,v): rec(w)
rec(base)
print("arities",ars,"patterns",len(pats)//2,"systems",len(sols))
def lexname(s,val):
    k=ars[s]
    for perm in itertools.permutations(range(k)):
        ok=all(val[p]==([p[1][i] for i in perm]<[p[3][i] for i in perm]) for p in pats if p[0]==s and p[2]==s)
        if ok: return "".join("xyzuvw"[i] for i in perm)
    return "NOT LEX"
import collections
out=collections.Counter()
for v in sols:
    n=[lexname(s,v) for s in range(len(ars))]
    cr=[p for p in sorted(pats) if len(ars)>1 and p[0]==0 and p[2]==1]
    print(n,"".join("<" if v[p] else ">" for p in cr))
if len(ars)>1: print("cross patterns",[(p[1],p[3]) for p in cr])
