import sys; sys.path.insert(0,'.')
from small import *
import traceback
P={}; A={0:[Z]}
for n in range(1,7):
    P[n]=[((i,x),) for x in A[n-1] for i in range(0,4) if (not x or x[0][0]<=i+1)]
    A[n]=[]
    for k in range(1,n+1):
        for p in P[k]:
            for x in A[n-k]:
                if not x or cmpp(p[0],x[0])>=0: A[n].append(p+x)
for n in P:
  for a in P[n]:
    if a[0][0]: continue
    try:
        s=ts(ONE,a); ok=o(s,lexcov)==a
        if not ok: print('NE',sh(a),[sh(x) for x in s],sh(o(s,lexcov)))
    except AssertionError as e:
        s=ts(ONE,a); print('AE',sh(a),[sh(x) for x in s],[sh(mu(x)) for x in s if iseps(x)],[sh(x) for x in loc(ONE,a)], e.args and str(e.args)[:80])
