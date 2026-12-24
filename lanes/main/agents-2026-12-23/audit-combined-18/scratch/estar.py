"""estar.py: independent check of rows-recognized/NOTE.md, Lemma E* and the bound used in its proof.
Ordinals below eps0 as descending tuples of exponents. Link trees: list of (flag, tree), a content item is always followed by an exponent item."""
import random,functools,itertools
Z=();ONE=(Z,)
def cmp(a,b):
    for x,y in zip(a,b):
        c=cmp(x,y)
        if c: return c
    return (len(a)>len(b))-(len(a)<len(b))
def add(a,b):
    if not b: return a
    return tuple(x for x in a if cmp(x,b[0])>=0)+b
def mulw(a,x): return (add(a[0],x),) if a and x else a # a·ω^x
def nu(t):
    s=ONE
    for f,y in t: s=add(s,nu(y)) if f=='c' else mulw(s,nu(y))
    return s
r=random.Random(5)
def tree(n):
    if n<=0: return []
    k=r.randint(0,min(3,n));o=[]
    for _ in range(k): o.append((r.choice('cx'),tree((n-k)//k)))
    if o and o[-1][0]=='c': o.append(('x',tree(0)))
    return o
def rows(ts): # preorder with parent, flag
    o=[]
    def go(t,p,f):
        k=len(o);o.append((p,f));[go(y,k,g) for g,y in t]
    for t in ts: go(t,-1,'')
    return o
def anc(R,i): 
    s=[]
    while i>=0: s.append(i);i=R[i][0]
    return s
def maps(U,V): # all maps with (1),(3),(5)
    AU=[anc(U,i) for i in range(len(U))];AV=[anc(V,i) for i in range(len(V))]
    def ok(f,i,v):
        for s in range(i):
            if (s in AU[i])!=(f[s] in AV[v]): return False
        p,g=U[i]
        if g=='x':
            c=AV[v];c=c[c.index(f[p])-1]
            if V[c][1]!='x': return False
        return True
    def go(f):
        i=len(f)
        if i==len(U): return f
        for v in range(f[-1]+1 if f else 0,len(V)):
            if ok(f,i,v):
                g=go(f+[v])
                if g: return g
        return None
    return go([])
def tot(ts): return functools.reduce(add,[nu(t) for t in ts],Z)
if __name__=='__main__':
    n=st=0
    for _ in range(60000):
        ts=[tree(r.randint(0,3)) for _ in range(r.randint(1,3))];y=tree(r.randint(0,9))
        f=maps(rows(ts),rows([y]))
        if f:
            n+=1;assert cmp(tot(ts),nu(y))<=0,(ts,y)
        # strict: no root goes to the root of y = the map goes into the items of y; test with y's root removed
        if y:
            g=maps(rows(ts),[(p-1,'' if p==0 else h) for p,h in rows([y])[1:]])
            if g: st+=1;assert cmp(tot(ts),nu(y))<0
    print('Lemma E*: maps',n,'strict case',st,'no exception')
    # bound in the proof: S, then x=1, then c=1: S·ω+1 against (S+C)·ω^X
    S=ONE;l=add(mulw(S,ONE),ONE);b=mulw(add(S,ONE),ONE);print('S=1, items exponent 1, content 1: value',l,'bound (S+C)w^X',b,'value > bound:',cmp(l,b)>0)
    w=0
    for _ in range(100000): # repaired bound (S+C)·ω^X + C
        S=nu(tree(4));T=S;C=X=Z
        for _ in range(r.randint(1,4)):
            v=nu(tree(3))
            if r.random()<.5: T=add(T,v);C=add(C,v)
            else: T=mulw(T,v);X=add(X,v)
        assert cmp(T,add(mulw(add(S,C),X),C))<=0;w+=1
    print('repaired bound (S+C)w^X + C:',w,'sequences, no exception')
