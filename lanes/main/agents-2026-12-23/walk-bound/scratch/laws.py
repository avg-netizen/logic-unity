import random,re,ast,sys
from collections import Counter
from model import *
roots=[tuple((tuple(s),l) for s,l in ast.literal_eval(L[5:])) for L in open('roots.log') if L.startswith('ROOT')]
def sample(L,steps,seeds):
    rnd=random.Random(5); seen=set()
    for R in roots:
        for k in range(5,min(len(R),L)):
            for _ in range(seeds):
                P=R[:k+1]
                for _ in range(steps):
                    seen.add(P); c=rnd.random()
                    if c<.45 and len(P)>5: Q=P[:rnd.randrange(max(4,len(P)-6),len(P))]
                    else: Q=step(P,rnd.choice([0,0,1,2,3]))
                    if Q is None: continue
                    P=Q[:rnd.randrange(max(5,len(P)-1),L+1)] if len(Q)>L else Q
    return seen
def crit(r): return fe(r[0],3)
def pp(P,n): return crit(P[n-1])
def check(X):
    """X tape: prefix-closed laws tested for its last row only."""
    out=[]; n=len(X); r=X[-1]; k=kind(r); c=r[0][:-2]
    a=c[-1]; ks=''.join(kind(X[x-1]) for x in c[-3:])
    if k in 'KFV':
        cr=c[-1] if k!='V' else c[-2]
        # children of the critical entry strictly between
        ch=[y for y in range(cr+1,n) if pp(X,y)==cr]
        out.append(f'{k} kind-of-crit {kind(X[cr-1])}, later children of crit before n: {Counter(kind(X[y-1]) for y in ch)}')
    return out
if __name__=='__main__':
    S=sample(40,40,12); S={P[:k] for P in S for k in range(5,len(P)+1)}|set(cone(13,60000))
    print(len(S),max(map(len,S)))
    print(Counter(kind(r) for P in S for r in P[-1:]))
    C=Counter(); ex={}
    for P in S:
        for w in check(P):
            C[w]+=1
            if w not in ex or len(ex[w])>len(P): ex[w]=P
    for w,c in sorted(C.items()): print(c,w)
