"""recall.py K seconds: all diagrams with at most K rows reached from D (a longer one keeps its first K rows until it is cut), breadth first.
At every completion by a mark b with trace t and end v: |rec(b)| = |rec(v)|?  Also (W) for the new diagrams.  To see marks beyond row K, each call is made in full."""
import time; from inv import *; import inv,iblp
cnt=collections.Counter(); bad=[]
old=iblp.markc
def watch(X,book,r):
    for b in r[2]:
        t=iblp.tr(X,r,b)
        if t and len(t)>1 and book[t[-2]-1]:
            q=len(book[t[-2]-1]); ok=len(book[b-1])==q; cnt['used mark','trace length',len(t),'record sizes equal',ok]+=1
            if not ok: bad.append((shX(X),r,t))
    return old(X,book,r)
iblp.markc=watch
def W(X):
    q=[0]+[r[1][-2] for r in X]
    for i,r in enumerate(X,1):
        x=i; S=set(r[1])-{i,0}
        while x>0: x=q[x]; S.discard(x)
        if S: return False
    return True
K,sec=int(sys.argv[1]),float(sys.argv[2]); t0=time.time(); st=rd(DD); seen={st}; todo=collections.deque([st]); full=True
while todo:
    if time.time()-t0>sec: full=False; break
    X=todo.popleft()
    if len(X)>3 and X[:-1] not in seen: seen.add(X[:-1]); todo.append(X[:-1])
    if piv(X[-1])<1: continue
    m=1
    while True:
        Y=iblp.expandX(X,m); cnt['calls']+=1
        if not W(Y): cnt['(W) fails']+=1
        for Z in ([Y[:len(X)]] if m==1 else [])+[Y[:K]]:
            if Z not in seen: seen.add(Z); todo.append(Z)
        if len(Y)>=K: break
        m+=1
print('K',K,'complete' if full else 'stopped','diagrams',len(seen),'left',len(todo)); [print(k,v) for k,v in sorted(cnt.items(),key=str)]; print(bad[:2])
