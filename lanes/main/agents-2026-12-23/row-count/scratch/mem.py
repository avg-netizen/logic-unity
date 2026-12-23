# is a tape in a chain cone? go down from the root, always cutting behind the first row that differs
from walk import *
def mk(s):
    g=[None]
    for w in s.split():
        g.append((w,) if w in 'BRV' else (w[0],)+tuple(map(int,w[1:].split(','))))
    return tuple(row(g,i) for i in range(1,len(g)))
def member(X,start=None):
    L=len(X); P=(start or fam(L//6+1))[:L]; n=0
    while True:
        c=0
        while c<min(len(P),L) and P[c]==X[c]: c+=1
        if c==L: return True,n
        if c==len(P): return False,kind(P)
        P=nxt(P[:c+1],L); n+=1
        if P is None: return False,None
def kids(A):   # shapes s with A+s in the cone, from the largest one down
    # largest: go down from the root to the last tape with prefix A
    X=A; L=len(X)+1; P=fam(L//6+1)[:L]
    out=[]
    while True:
        c=0
        while c<len(X) and c<len(P) and P[c]==X[c]: c+=1
        if c<len(X):
            if c==len(P): return None
            P=nxt(P[:c+1],L); continue
        if len(P)==len(X): return out[::-1]
        out.append(kind(P).split()[-1]); P=nxt(P,L)
if __name__=='__main__':
    W=walk(9);S=set(W)
    assert all(member(P)[0] for P in S)
    import collections
    k=collections.defaultdict(list)
    for P in W:
        if len(P)>2:k[P[:-1]].append(kind(P).split()[-1])
    assert all(kids(P)==[x for x in reversed(list(dict.fromkeys(k.get(P,[]))))] for P in S if len(P)<9); print('ok')
