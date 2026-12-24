# six_list.py ROWS: all valid stable tapes with that many rows, longest row exactly 6 (rows of length 6 have step 2 or 3), in the input form of w5.cpp
import sys,itertools
from rules import *
def rowsw(m,w=6):
    out=[]
    for k in range(1,w-1):
        for c in itertools.combinations(range(m),k):
            t=c+(m,m+1); n=len(t)
            for s in ([n//2] if n%2 else [1] if n==4 else [n//2-1,n//2]): out.append((t,s))
    return out
def tapes(n,w=6):
    T=[B]
    for m in range(3,n+1): T=[t+[r] for t in T for r in rowsw(m,w)]
    return T
if __name__=='__main__':
    n=int(sys.argv[1]); a=b=0
    for t in tapes(n):
        if max(len(r) for r,_ in t)!=6: continue
        a+=1
        if stable(t): b+=1; print(show(t))
    print('valid',a,'stable',b,file=sys.stderr)
