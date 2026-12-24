# over.py: all rows of length at most 5 that may follow a given tape T (T + row stable); which of these tapes reach which (then rank >=, if there is a rank).
import sys, itertools, functools
from rules import *
def rows(n,w=5):
    out=[((x,n,n+1),1) for x in range(n)]+[((x,y,n,n+1),1) for x,y in itertools.combinations(range(n),2)]
    if w>=5: out+=[(c+(n,n+1),2) for c in itertools.combinations(range(n),3)]
    return out
def rc(X,Q,limit=4000):
    try: return reach(X,Q,limit)
    except Exception as e: return 'err'
def tops(T,limit=4000,verbose=True):
    n=len(T)+1; C=[r for r in rows(n) if stable(T+[r])]
    R={}
    for a in C:
        for b in C:
            if a!=b: R[a,b]=rc(T+[a],T+[b],limit)
    ge=lambda a,b: isinstance(R[a,b],int)
    top=[a for a in C if not any(ge(b,a) and not ge(a,b) for b in C if b!=a)]
    if verbose:
        print('over',show(T)[len(show(S))+1:],':',len(C),'stable rows of',len(rows(n)))
        for a in sorted(C,key=lambda a:-sum(ge(a,b) for b in C if b!=a)):
            print('  ',a,'reaches',sum(ge(a,b) for b in C if b!=a),'limit',sum(R[a,b]=='limit' for b in C if b!=a),'TOP' if a in top else '')
    return top,R
if __name__=='__main__':
    A=S+[((2,3,4,5),1)]; P=A+[((2,3,4,5,6),2)]
    tops(S); tops(A); tops(P)
