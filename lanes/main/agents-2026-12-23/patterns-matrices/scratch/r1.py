#!/usr/bin/env python3
"""r1.py N: order 1 exactly. Pure R1 below eps_0 from Carlson's recurrence theorems (arXiv 1603.02100, introduction):
components I_x of <=1; I_(b+w^a) ~ I_(w^a); (min I_(w^a), max I_(w^a)] ~ (0, max I_a]. Ordinals: tuples of exponents, not increasing.
e(P) = least maximum of a covering of P (forest, as one-row array) into R1."""
import sys, itertools
from functools import lru_cache
sys.setrecursionlimit(10000)
Z=(); ONE=(Z,)
def add(a,b): # ordinal sum
    if not b: return a
    return tuple(x for x in a if x>=b[0])+b   # tuple comparison = ordinal comparison for normal forms
def leftsub(a,b): # b = a + r, a <= b
    i=0
    while i<len(a) and i<len(b) and a[i]==b[i]: i+=1
    return b[i:]
@lru_cache(None)
def mx(g):  # max I_g
    return Z if g==Z else add(tot(g),mx(g[-1]))
@lru_cache(None)
def tot(x): # min I_x
    if x==Z: return Z
    b,g=x[:-1],x[-1]
    s=add(tot(b),mx(b[-1])) if b else Z          # max I_b
    return add(s,ONE) if g==Z else add(add(s,ONE),(g,))
def comp(a): # index x with min I_x <= a <= max I_x, by terms
    # the least x with mx(x) >= a ; build from CNF guesses: x has the form of a with finitely many corrections, search greedily
    x=Z
    if mx(x)>=a: return x
    while True:
        # largest exponent g with tot(x+w^g) <= a ; candidates: exponents in a, and 0
        best=None
        for g in sorted(set(a)|{Z},reverse=True):
            y=add(x,(g,))
            if y[:len(x)]==x and tot(y)<=a: best=y; break
        if best is None: raise Exception((x,a))
        x=best
        if tot(x)<=a<=mx(x): return x
def least(prev,g): # least a > prev whose root type is >= g : (a, a+max I_g] has <=1-room for g
    x=comp(prev); d=leftsub(tot(x),prev); t=x[-1] if x else Z
    if x and mx(t)>d:
        r=least(d,g) if True else None
        if r is not None and r<=mx(t): return add(tot(x),r)
    y=tuple(z for z in x if z>=g)+(g,)
    return tot(y)
def forest(s): # one-row array -> list of trees
    out=[]; i=0
    while i<len(s):
        j=i+1
        while j<len(s) and s[j]>s[i]: j+=1
        out.append(forest(s[i+1:j])); i=j
    return out
def place(prev,F): # least top of F placed above prev (prev None: from 0)
    for T in F:
        if T:
            t=place(Z,T); g=least_index(t)
        else: t=Z; g=Z
        if prev is None: a=tot((g,)) if g!=Z or T else Z
        else: a=least(prev,g)
        prev=add(a,t)
    return prev
def least_index(t): # least g with max I_g >= t
    x=comp(t); return x
def show(a):
    if a==Z: return '0'
    o=[]
    for e,g in itertools.groupby(a):
        k=len(list(g)); o.append(str(k) if e==Z else ('w' if e==ONE else 'w^('+show(e)+')')+('' if k==1 else str(k)))
    return '+'.join(o)
def exp(s,n):
    c=s[-1]; r=[i for i in range(len(s)-1) if s[i]<c]
    return s[:-1] if not r else s[:-1]+s[r[-1]:-1]*n
def std(s): # iterated base-omega normal form
    F=forest(s)
    return all(std(tuple(x)) for x in seqs(s)) and all(a>=b for a,b in zip(seqs(s),seqs(s)[1:])) if s else True
def seqs(s):
    out=[];i=0
    while i<len(s):
        j=i+1
        while j<len(s) and s[j]>s[i]: j+=1
        out.append(tuple(x-s[i]-1 for x in s[i+1:j])); i=j
    return out
if __name__=='__main__':
    N=int(sys.argv[1]); allp=[]
    def gen(s):
        if s: allp.append(s)
        if len(s)<N:
            for v in range((s[-1]+2) if s else 1): gen(s+(v,))
    gen(())
    e={s:place(None,forest(s)) for s in allp}; S=sorted(s for s in allp if std(s))
    print('patterns of order 1 up to',N,'points:',len(allp),'standard:',len(S))
    for s in S[:0]+[x for x in S if len(x)<=3]: print('  ',s,show(e[s]))
    print('e strictly increasing on the standard ones:',all(e[a]<e[b] for a,b in zip(S,S[1:])))
    V={e[s] for s in S}; bad=[s for s in allp if e[s] not in V]
    print('patterns whose e is not that of a standard one with <=',N,'points:',len(bad),[(s,show(e[s])) for s in bad[:4]])
    g=0; w=[]; vals=sorted(set(e.values()))
    for s in allp:
        lo=[v for v in vals if v<e[s]]
        if lo and place(None,forest(exp(s,N+3)))<lo[-1]: g+=1; w.append((s,show(e[s]),show(lo[-1])))
    print('gap test: a smaller value above all expansions tested:',g,w[:4])
