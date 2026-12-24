# first.py: the tapes F+..., in the order of the run below P, that are linked sums of F
from path import *
Y=F+parse('0,1,2,6,7/2 2,6,7,8/1')
def below(X,T):
    n=0
    while n<3000:
        c=0
        while c<min(len(X),len(T)) and X[c]==T[c]: c+=1
        if c==len(T): return n
        if c==len(X) or c<2: return None
        X=call(X[:c+1],len(T)); n+=1
    return None
print('Y below P after',below(P,Y),'; below F+(0,1,2,3,6,7)/3 after',below(F+parse('0,1,2,3,6,7/3'),Y))
X=Y
for k in range(12):
    print(k,len(X),lab(X)[:2],show(X[5:])[:200])
    if rule(X) in (1,4): break
    X=call(X)
X=S+parse('2,3,4,5/1'); print('the same without F:')
for k in range(12):
    print(k,len(X),lab(X)[:2],show(X[2:])[:200])
    if rule(X) in (1,4): break
    X=call(X)
