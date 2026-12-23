from un import *
import collections
n=int(sys.argv[1]);c=collections.Counter();bad=0
for p in tapes(n):
    if stable(p): c['stable']+=1; continue
    q=comp(p)
    try: a=rank(p)
    except (Hard,RecursionError): c['hard']+=1; continue
    try: b=rank(q)
    except (Hard,RecursionError): c['hard c']+=1; continue
    c['same' if a==b else 'differ']+=1
    if a!=b and bad<12: bad+=1; print(show(p),sr(a),'| completed',show(q),sr(b))
print(n,c)
