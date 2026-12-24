# universe.py: tapes over S. X5: all valid with 4 or 5 rows. X6: X5 with a row of the vocabulary. X7: linked rows (Dump.7.log), and rows of the small vocabulary.
from norm import *
Sx='(0,1,2)/1(0,1,2,3)/1(0,1,2,3,4)/2'
def load(f): return [l.strip() for l in open(f) if l.startswith(Sx)]
linked={i:set() for i in range(4,8)}
for n in (4,5,6,7):
    for l in load('Dump.%d.log'%n): linked[n].add(rd(l)[-1])
def one(i): return ((0,1,2,i,i+1),2)
def lim(p,i): return ((0,1,2,p,i,i+1),3)
def voc(i,small=False):
    v=[one(i)]+[lim(p,i) for p in range(3,i)]
    if small: return v+[((3,4,i,i+1),1)]
    return v+sorted(x for x in linked[i] if x not in v)
def X5(): return [tuple(rd(l)) for f in ('Dump.a4.log','Dump.a5.log') for l in load(f)]
def X6(): return [P+(r,) for P in X5() if len(P)==5 for r in voc(6)]
def X7():
    A=[tuple(rd(l)) for l in load('Dump.7.log')]
    B=[tuple(S)]
    for i in (4,5,6,7): B=[P+(r,) for P in B for r in voc(i,True)]
    return list(dict.fromkeys(A+B))
