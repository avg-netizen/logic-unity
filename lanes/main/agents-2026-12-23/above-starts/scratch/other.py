# other.py: does a ranked class contain Y or a tape of its run; does a tape with at most five rows reach F or Y
import sys
from first import *
from rules import copied
import itertools
from classes import colored,packed
import script
X=Y
for k in range(4):
    print('class test',k,script.tape(X) is not None,colored(X),packed(X))
    if rule(X)==4: break
    X=call(X)
def cands(c):
    i=c+1
    for n in range(1,i+1):
        for q in itertools.combinations(range(i),n):
            r=q+(i,i+1); L=len(r)
            for l in ([(L-1)//2] if L%2 else [1] if L==4 else [L//2,L//2-1]):
                yield (r,l)
def ok(P):
    try: return stable(P) and (rule(P) in (1,2,3,4) or bool(call(P)))
    except Exception: return False
B=S[:2]; n=[0,0]; hit={}
def reach(X,T,lim=300):
    for i in range(lim):
        c=0
        while c<min(len(X),len(T)) and X[c]==T[c]: c+=1
        if c==len(T): return i
        if c==len(X) or c<2: return None
        X=call(X[:c+1],len(T))
    return 'open'
for r3 in cands(2):
    for r4 in cands(3):
        Q=B+[r3,r4]
        if not ok(Q): continue
        n[0]+=1; v=reach(Q,F)
        if v is not None: hit[show(Q[2:])]=v
        for r5 in cands(4):
            Z=Q+[r5]
            if not ok(Z): continue
            n[1]+=1; v=reach(Z,F)
            if v is not None: hit[show(Z[2:])]=(v,'script' if script.tape(Z) is not None else '', 'colored' if colored(Z) else '','packed' if packed(Z) else '')
print('tapes with 4 and 5 rows',n,'reaching F:',len(hit))
for k in hit: print('  ',k,hit[k])
