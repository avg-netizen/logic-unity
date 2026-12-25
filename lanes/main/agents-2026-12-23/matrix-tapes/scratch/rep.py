"""'T represents A': the columns of A are found as rows of T, in order, other rows may stand between; the last row of T belongs to the last column.
Test: from the image f(A), for n = 1, 2, is a tape reached by calls that represents A[n]?   usage: rep.py L [seconds per matrix]"""
import sys,random,time; sys.path.insert(0,'.')
from tp import *
LOOSE=ALIAS=True
def shape(A):
    par=parents(A); out=[]
    for i,(x,y) in enumerate(A):
        D=par[0][i]; R=par[1][i]
        if y==0: out.append(('P',D)); continue
        E=D
        while E!=R and A[E][1]!=y: E=par[0][E]
        out.append(('N',D,E) if E!=R else ('O',R,A[R][1]))
    return out
def build(A):
    rows=[]; inf=[]
    def add(*r): rows.append(r); return 3+len(rows)
    for s in shape(A):
        k=4+len(rows)
        if s[0]=='P':
            j=3 if s[1]<0 else inf[s[1]]['blk'][0]; r=add(0,1,2,j,k,k+1); inf.append(dict(blk=[r],src=(j,r)))
        elif s[0]=='O':
            x,y=inf[s[1]]['src']; e=add(x,y,k,k+1); r=add(x,y,k,k+1,k+2); inf.append(dict(blk=[e,r],lev=(x,y,k),src=(k,r),op=1))
        else:
            l=inf[s[2]]['lev']; D=inf[s[1]]; j=D['blk'][-1] if D.get('op') else D['blk'][0]
            if j<=l[2]: return None
            r=add(*l,j,k,k+1); t=add(*l,k+1,k+2); inf.append(dict(blk=[r,t],lev=l,src=(j,r)))
    if any(a>=b for r in rows for a,b in zip(r,r[1:])): return None
    return T(*rows)
def represents(T_,A,sh_=None):
    """backtracking; pointers may go to any row of the block of the parent"""
    rows=T_[0]; n=len(rows); s=sh_ or shape(A); K=len(s)
    where={}
    for i,r in enumerate(rows): where.setdefault(r[:-2],[]).append(i+1)
    cnt=[0]
    def aim(d):
        # rows that stand for the column: its own, and openers directly above it (the source of a level is the place it hangs on)
        return d['blk']+([e for e in where.get(d['src'],[]) if e not in d['blk']] if ALIAS else [])
    def go(i,pos,inf,J):
        cnt[0]+=1
        if cnt[0]>20000: return False
        if i==K: return pos==n
        c=s[i]; lastc=i==K-1
        if c[0]=='P':
            if c[1]<0: js=[J] if J is not None else list(range(3,n))
            else: js=aim(inf[c[1]])
            for j in js:
                for r in where.get((0,1,2,j),[]):
                    if r>max(pos,j) and (not lastc or r==n) and go(i+1,r,inf+[dict(blk=[r],src=(j,r))],j if c[1]<0 else J): return True
            return False
        if c[0]=='O':
            x,y=inf[c[1]]['src']
            for e in where.get((x,y),[]):
                if e>pos:
                    for r in where.get((x,y,e),[]):
                        if r>e and (not lastc or r==n) and go(i+1,r,inf+[dict(blk=[e,r],lev=(x,y,e),src=(e,r))],J): return True
            return False
        l=inf[c[2]]['lev']
        for j in aim(inf[c[1]]):
            if j<=l[2]: continue
            for r in where.get(l+(j,),[]):
                if r>max(pos,j):
                    for t in where.get(l,[]):
                        if t>r and (not lastc or t==n) and go(i+1,t,inf+[dict(blk=[r,t],lev=l,src=(j,r))],J): return True
                    if LOOSE:                       # the rows that a completion put after the node stand for its tail
                        t=r
                        while t<n and rows[t][:2]==l[:2] and len(rows[t])>=8 and r in rows[t]: t+=1
                        if t>r and (not lastc or t==n) and go(i+1,t,inf+[dict(blk=[r,t],lev=l,src=(j,r))],J): return True
        return False
    return go(0,3,[],None)
def search(t,A,sec,maxrows=70,maxstep=160):
    s=shape(A); end=time.time()+sec; seen=set(); tries=0
    while time.time()<end:
        p=t; tries+=1
        for _ in range(maxstep):
            m=random.choice((0,1,1,2)); p=call(p,m)
            if p is None or len(p[0])>maxrows or len(p[0])<3+len(A): break
            if p in seen: continue
            seen.add(p)
            if represents(p,A,s): return p
            if time.time()>end: break
    return None
if __name__=='__main__':
    L=int(sys.argv[1]); sec=float(sys.argv[2]) if len(sys.argv)>2 else 2; random.seed(7)
    st=sorted({A for n in range(1,L+1) for A in standard(2,n)},key=lambda A:(len(A),A))
    ok=0;bad=[];no=[]
    for A in st:
        t=build(A)
        if t is None or not B.is_blp(t): no.append(A); continue
        assert represents(t,A)
        for n in(1,2):
            C=expand(A,n)
            if not C or (n==2 and C==expand(A,1)): continue
            r=search(t,C,sec)
            if r: ok+=1
            else: bad.append((A,n))
    print('matrices',len(st),'no tape',[ms(a) for a in no[:4]],len(no),'found',ok,'not found',len(bad))
    for A,n in bad[:14]: print('  ',ms(A),n,'[n]=',ms(expand(A,n)),'  f=',sh(build(A)))
