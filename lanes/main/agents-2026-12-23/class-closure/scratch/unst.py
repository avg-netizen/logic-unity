# unstable tapes among the census lines read from stdin (first word = class answers); prints answers and tape
import sys
seen={}
def unstable(P):
    for s,l in P:
        if len(s)>3 and len(s)%2==1:
            lo,hi=s[l-1],s[l]
            r=P[hi-1][0]
            if lo<r[-3]<hi: return True
    return False
for L in sys.stdin:
    if '->' not in L: continue
    a=L.split()[0]
    t=[w for w in L.split('->')[0].split() if '/' in w and ',' in w]
    P=[(tuple(map(int,w.split('/')[0].split(','))),int(w.split('/')[1])) for w in t]
    k=' '.join(t)
    if '1' not in a: continue
    if unstable(P): seen[k]=a
for k in seen: print(seen[k],k)
