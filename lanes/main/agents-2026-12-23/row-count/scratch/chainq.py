from walk import *
S=set(walk(11))
import collections
D=collections.defaultdict(list)
for P in S:
    k=kind(P).split()
    if k[:7]==['B','B','R','N3','N4','N5','N6'] and all(x[0]=='N' for x in k[7:]):
        D[len(k)-7].append(tuple(int(x[1:]) for x in k[7:]))
for j in sorted(D): print(j,len(D[j]),sorted(D[j]) if len(D[j])<150 else '')
# number of children in the prefix tree by level
ch=collections.Counter(P[:-1] for P in S if len(P)>2)
for l in range(3,11):
    c=collections.Counter(ch[P] for P in S if len(P)==l); print(l,sorted(c.items()))
