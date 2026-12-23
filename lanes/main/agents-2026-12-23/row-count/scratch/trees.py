from tops2 import *
import itertools
s,T=build([2,1,0]); z0=len(s.split())
top=T[-1]
def tree(items):
    r=s; n=z0
    for ch in items:
        r+=' S%d,%d'%(top,z0); n+=1; p=n
        for c in ch: r+=' S%d,%d'%(T[c],p); n+=1
    return r
ok={}
for a,b,c,d in itertools.product(range(3),repeat=4):
    ok[(a,b),(c,d)]=member(mk(tree([(a,b),(c,d)])))[0]
print(sum(ok.values())); print([k for k,v in ok.items() if v])
print('one level',[ (a,b) for a in range(3) for b in range(3) if member(mk(tree([(a,b)])))[0]])
print('one',[ (a,b) for a in range(3) for b in range(3) if member(mk(tree([(a,),(b,)])))[0]])
x=tree([(2,)]);print(x,kids(mk(x)))
x=tree([(2,2)]);print(x,kids(mk(x)))
x=tree([(1,)]);print(x,kids(mk(x)))
