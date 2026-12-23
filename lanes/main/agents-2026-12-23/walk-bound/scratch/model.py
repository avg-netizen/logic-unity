"""The raw step of RawBLP.lean on tapes; a tape is a tuple of rows (entries, step)."""
def fe(t,k): return t[len(t)-k] if 0<=len(t)-k<len(t) else 0
def ap_entry(t,l,x):
    if fe(t,l+1)<x: return None
    if x<t[0]: return x
    if x<fe(t,l+2): return t[t.index(x)+l] if x in t else None
    return fe(t,2)+x-fe(t,l+2)
def ap(s,t,l):
    if len(t)<l+2 or fe(t,l+2)==0: return None
    r=[ap_entry(t,l,x) for x in s]
    return None if None in r else tuple(r)
def copied(p):
    if len(p)==2: return None
    t,l=p[-1]
    if len(t)<l+2 or fe(t,l+2)<1: return None
    a=fe(t,l+2); out=[]
    for s,k in p[a-1:a-1+fe(t,l+1)-a]:
        q=ap(s,t,l)
        if q is None: return None
        out.append((q,k))
    return p[:-1]+tuple(out)
def case(p):
    if len(p)==2: return 'zero'
    if copied(p) is None: return 'del'
    s,l=p[-1]
    if s[:3]==(0,1,2) and len(s)==6 and l==3: return 'limit'
    if s[:3]==(0,1,2) and len(s)==5: return 'successor'
    return 'M'
def suitable(s): return len(s)>3 and len(s)%2==1
def chain(p,lo,x):
    out=[x]; f=x
    while f>0 and lo<x:
        x=fe(p[x-1][0],3) if x-1<len(p) else 0
        out.append(x); f-=1
    return out
def fullcomp(p,i):
    s,l=p[i-1]
    T=sorted(chain(p,s[l-1],s[l])[1:-1]); u=len(T)
    if u==0: return p
    rows=[(s[:l]+tuple(T[:r+1])+s[l:-1]+tuple(range(i+1,i+r+2)),l+r+1) for r in range(u)]
    last=(s[:l]+tuple(T)+s[l:-1]+tuple(range(i+1,i+u+2)),l+u)
    return p[:i-1]+tuple(rows)+(last,)+tuple((tuple(x+u if i<x else x for x in r),k) for r,k in p[i:])
def M(p):
    q=copied(p)
    if q is None: return None
    r=q
    for k in [k for k in range(len(q)-1,-1,-1) if suitable(q[k][0])]: r=fullcomp(r,k+1)
    return r
def E(p,m):
    a=fe(p[-1][0],3); q=p[:-1]
    for _ in range(m):
        q=copied(q+(((a,len(q)+1,len(q)+2),1),))
        if q is None: return None
    return q
def step(p,j):
    c=case(p)
    if c in('del','successor'): return p[:-1] if j==0 else None
    if c=='M': return M(p) if j==0 else None
    if c=='limit': return E(p,j+1)
    return None
def kind(r):
    s,l=r
    if s[0]==0: return {5:'R',6:'N'}.get(len(s),'B')
    return {(4,1):'K',(5,2):'F',(6,3):'S',(7,3):'V'}.get((len(s),l),'?')
ROOT1=tuple([((0,1,2),1),((0,1,2,3),1),((0,1,2,3,4),2),((0,1,2,3,4,5),3),((3,4,5,6),1),((3,4,5,6,7),2),((5,6,7,8),1),((0,1,2,6,8,9),3),((3,4,9,10),1),((0,1,2,9,10,11),3),((3,4,9,11,12),2),((0,1,2,9,12,13),3),((3,4,9,11,13,14),3),((0,1,2,9,14,15),3),((3,4,9,13,15,16),3),((0,1,2,9,16,17),3),((3,4,9,17,18),2),((0,1,2,9,18,19),3),((3,4,9,17,19,20),3),((0,1,2,9,20,21),3),((3,4,9,19,21,22),3),((0,1,2,9,22,23),3)])
def cone(L,cap,root=ROOT1):
    seen={root[:L]}; todo=[root[:L]]
    for P in todo:
        if len(seen)>cap: break
        for Q in [step(P,j) for j in (0,1,2)]+([P[:-1]] if len(P)>4 else []):
            if Q is None: continue
            Q=Q[:L]
            if len(Q)>=4 and Q not in seen: seen.add(Q); todo.append(Q)
    return todo
if __name__=='__main__':
    for L in (6,8,10): print(L,len(cone(L,10**5)))
