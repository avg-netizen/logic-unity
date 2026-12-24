"""Calls on tapes with rows of at most five entries; candidates for an invariant that keeps rows short.
A row is a tuple; the step is 1 for 3 and 4 entries, 2 for 5."""
import itertools,sys,random
def step(s): return 1 if len(s)<=4 else (len(s)-1)//2 if len(s)%2 else None
def ap(s,t,l):
    a,b,z,h=t[-l-2],t[-l-1],t[-2],t[0]; o=[]
    for x in s:
        if b<x: return None
        if x<h: o.append(x)
        elif x<a:
            if x not in t: return None
            o.append(t[t.index(x)+l])
        else: o.append(z+x-a)
    return tuple(o)
def copied(p):
    if len(p)==2: return None
    t=p[-1]; l=step(t)
    if len(t)<l+2 or t[-l-2]<1: return None
    q=list(p[:-1])
    for r in p[t[-l-2]-1:t[-l-1]-1]:
        s=ap(r,t,l)
        if s is None: return None
        q.append(s)
    return tuple(q)
def complete(p):
    """all 5-rows complete: row(c)[-3] <= q"""
    return all(len(s)!=5 or p[s[2]-1][-3]<=s[1] for s in p)
def rows_at(i):
    v=[]
    for k in (1,2,3):
        for c in itertools.combinations(range(i),k): v.append(tuple(c)+(i,i+1))
    return v
base=((0,1,2),(0,1,2,3))
def good_pair(p,i,r,t):
    """r=5-row at i (1-based), t row after i"""
    if len(t)==3: return True
    if t[0]!=r[2] or not (t[1]<=i<t[2]): return True
    tgt=t[1] if len(t)==4 else t[2]
    return p[tgt-1][-3]<=r[1]
def G(p):
    for j,t in enumerate(p):
        for i in range(j):
            r=p[i]
            if len(r)==5 and not good_pair(p,i+1,r,t): return False
    return True
def inv(p): return all(len(s)<=5 for s in p) and complete(p) and G(p)
def nxt(p):
    q=copied(p)
    if q is None: return p[:-1]
    if p[-1][:3]==(0,1,2) and len(p[-1])==5: return p[:-1]
    return q
if __name__=="__main__":
    N=int(sys.argv[1])
    lev=[base]; bad=0
    for n in range(3,N+1):
        lev=[p+(r,) for p in lev for r in rows_at(n) if inv(p+(r,))]
        b=0
        for p in lev:
            q=nxt(p)
            if not inv(q):
                b+=1
                if b<=6: print("not kept:",p[2:],"->",q[2:],"complete",complete(q),"G",G(q))
        print("rows",n,"tapes",len(lev),"not kept",b)
    p=base+((0,1,2,3,4),(2,4,5)); k=0
    while k<int(sys.argv[2]) and len(p)<4000:
        if not complete(p): print("incomplete at",k,len(p)); break
        if k<400 and not G(p): print("G fails at",k); break
        p=nxt(p); k+=1
    print("run",k,len(p))
