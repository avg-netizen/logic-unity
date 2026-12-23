"""The definitions of EXPOSITION.md, sections 1, 4 and appendix B, written from the text alone."""
import re
B=[((0,1,2),1),((0,1,2,3),1)]
def parse(s):
    out=[]
    for m in re.finditer(r'\(([\d,\s]+)\)(?:/(\d+))?',s):
        r=tuple(int(x) for x in m.group(1).split(','))
        n=len(r); st=int(m.group(2)) if m.group(2) else (n//2 if n%2 else 1 if n==4 else None)
        assert st is not None, r
        out.append((r,st))
    return out
S=parse('(0,1,2)(0,1,2,3)(0,1,2,3,4)')
def show(P):
    return ''.join('('+','.join(map(str,r))+')'+('' if len(r)%2 or len(r)==4 else '/%d'%s) for r,s in P)
def valid(P):
    if P[:2]!=B: return False
    for i,(r,s) in enumerate(P,1):
        n=len(r)
        if n<3 or r[-2:]!=(i,i+1) or any(a>=b for a,b in zip(r,r[1:])): return False
        ok=(n%2 and s==n//2) or (n==4 and s==1) or (n%2==0 and n>4 and s in(n//2,n//2-1))
        if not ok: return False
    return True
def copy(P):
    t,l=P[-1]; a=t[-(l+2)]; b=t[-(l+1)]
    if a==0: return None
    d=t[-2]; out=[]
    for r,s in P[a-1:b-1]:
        q=[]
        for x in r:
            if x>=a: q.append(x+d-a)
            elif x<t[0]: q.append(x)
            elif x in t: q.append(t[t.index(x)+l])
            else: return None
        out.append((tuple(q),s))
    return P[:-1]+out
def complete(P,i):
    t,l=P[i-1]; p=t[l-1]; x=t[l]; met=[]
    y=P[x-1][0][-3]
    while y>p: met.append(y); y=P[y-1][0][-3]
    T=tuple(sorted(met)); u=len(T)
    if not u: return P
    A=t[:l]; M=t[l:2*l-1]
    new=[(A+T[:r]+M+tuple(range(i,i+r+1)),l+r) for r in range(1,u+1)]+[(A+T+M+tuple(range(i,i+u+2)),l+u)]
    return P[:i-1]+new+[(tuple(x+u if x>i else x for x in r),s) for r,s in P[i:]]
def compall(P):
    for i in [i for i in range(len(P),0,-1) if len(P[i-1][0])%2 and len(P[i-1][0])>3]: P=complete(P,i)
    return P
def rule(P):
    if len(P)==2: return 1
    if copy(P) is None: return 2
    t,l=P[-1]
    if t[:3]==(0,1,2) and len(t)==5: return 3
    if t[:3]==(0,1,2) and len(t)==6 and l==3: return 4
    return 5
def call(P,i=0):
    r=rule(P)
    if r in(2,3): return P[:-1]
    if r==5: return compall(copy(P))
    if r==4:
        a=P[-1][0][3]; Q=P[:-1]
        for _ in range(i+1):
            n=len(Q); Q=copy(Q+[((a,n+1,n+2),1)])
        return Q
def finite_rank(P):
    k=c=0
    while rule(P)!=1:
        r=rule(P); assert r!=4; k+=(r==3); P=call(P); c+=1
    return k,c
# section 4 and appendix B.2
def eps(j): return [((3,4,j,j+1),1),((0,1,2,j,j+1,j+2),3)]
def link(p,k): return ((0,1,2,p,k,k+1),3)
def six(j,k): return [((3,4,j,k,k+1),2),link(j,k+1),((3,4,j,k,k+2,k+3),3),link(j,k+3),((3,4,j,k+2,k+4,k+5),3),link(j,k+5)]
def J(n,j):
    R=eps(j)
    for _ in range(n): R=R+six(j,j+len(R))
    return R
def place(a,k,V): return [(tuple(x if x<3 else a if x==3 else x+k-4 for x in r),s) for r,s in V]
def jump(n,Pp,Q,j):
    R=J(n,j); k=j+len(R); R=R+six(j,k)[:4]; R=R+place(k+2,k+4,Pp); return R+place(k,j+len(R),Q)
E=S+parse('(0,1,2,3,4,5)/3 (3,4,5,6)(3,4,5,6,7)(5,6,7,8)(0,1,2,6,8,9)/3')
def T(n): return E+J(n+1,9)
def cut(P,k): return P[:k]
