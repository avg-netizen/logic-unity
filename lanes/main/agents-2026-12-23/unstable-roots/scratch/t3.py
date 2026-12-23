from ord import *
import collections
n=int(sys.argv[1]);c=collections.Counter();bad=0
for p in tapes(n):
    if stable(p): continue
    q=comp(p)
    r=[]
    for x in(p,q):
        try:r.append(rk(x,20000))
        except (Hard,RecursionError): r.append(None)
    a,b=r
    k='P '+('hard' if a is None else 'fin' if all(e==() for e in a) else 'inf')+' cP '+('hard' if b is None else '=' if a==b else '?' if a is None else '>' if b>a else 'LESS')
    c[k]+=1
    if c[k]<=6: print(k,'|',show(p),so(a) if a is not None else '-','| completed',show(q),so(b) if b is not None else '-')
print(n,c)
