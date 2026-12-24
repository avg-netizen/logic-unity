#!/usr/bin/env python3
"""uread.py: tests of PROOF.md of unique-reading. Definitions: the program audit-mixed/scratch/sec2.py (from the text of the paper proof), sources: those of finite-rest/scratch/reading.py and random ones with longer words and more raises.
1. value: R_0(p) = R_0(q) => p<0> = q<0>, also between different levels: R_k(p) = R_l(q) => p<k> = q<l>.
2. readings: for each tape ALL ways to read it (every first piece, every length of the second piece, every choice in the stream, every level) are listed; there must be exactly one.
3. the row lemmas (A)-(D); 4. pack keeps rows and value."""
import sys,os,random,collections,time
S=os.path.dirname(os.path.abspath(__file__));f=os.path.join(S,'../../audit-mixed/scratch/sec2.py')
sys.argv=['sec2.py','none'];T={'__file__':f};exec(open(f).read().split("if sys.argv[1]=='gen':")[0],T)
rows,comp=T['rows'],T['comp'];F=T['F'];mp=T['mp']
Tb,Bl,dbl,up,node,slot,rel=(T[x] for x in 'T Bl dbl up node slot rel'.split())
from functools import lru_cache
Tb=lru_cache(None)(Tb)
def unr(n,V): return mp(lambda x: x if x<3 else 3 if x<4+n else x-n,V)
def dn(o,W,V): return mp(lambda x: x if x<o else max(x-W,0),V)
memo={}
def reads(k,U):
    """all readings of the tape U (a tuple) at levels >= k: 's', or (l, reading of P, reading of Q, events)"""
    if (k,U) in memo: return memo[k,U]
    out=[]
    if list(U)==F: out=['s']
    elif list(U[:5])==F:
        l=k
        while len(Tb(l,5))+19<=len(U): out+=moves(l,U);l+=1
    memo[k,U]=out;return out
def moves(l,U):
    out=[]
    for i in range(len(U)):
        P=list(U[:i]);j=slot(P);t=Tb(l,j);j2=j+len(t);B=Bl(P,j,j2);H=t+B
        if list(U[i:i+len(H)])!=H: continue
        ps=reads(l,U[:i])
        if not ps: continue
        Z=list(U[i+len(H):]);de=j2-4+len(B)
        for n in range(len(Z)+1):
            Y=Z[:n];Y1=unr(de,Y)
            if rel(j2-3,de,Y1)!=Y: continue
            qs=reads(l,tuple(Y1))
            if not qs: continue
            Q=Y1
            def L(jj):
                tt=Tb(l,jj);return tt+dbl(Q,Bl(P,jj,jj+len(tt)),jj+len(tt))
            o=slot(P+L(j));Lo=L(o)
            for ev in stream(l,o,Lo,[],Z[n:]):
                for p in ps:
                    for q in qs: out.append((l,p,q,ev))
    return out
def stream(l,o,L,xs,V):
    if not V: return [()]
    W=sum(xs);out=[]
    for m in range(len(xs)):
        if V[0]==node(o+sum(xs[:m]),o+W): out+=[(m,)+r for r in stream(l,o,L,xs+[1],V[1:])]
    lu=up(o,W,L);la=len(L)
    if V[:la]==lu:
        for n in range(len(V)-la+1):
            Y=V[la:la+n];Y1=unr(o-4+la,dn(o,W,Y))
            if up(o,W,rel(o-3,o-4+la,Y1))!=Y: continue
            es=reads(l,tuple(Y1))
            if es:
                for r in stream(l,o,L,xs+[la+n],V[la+n:]): out+=[(('k',e),)+r for e in es]
    return out
def ev(k,p):
    """the reading of a source: its event form with levels, raise in front of a seed dropped"""
    if p=='s': return 's'
    if p[0]=='r': return ev(k+1,p[1])
    d=len(p[3]);return (k,ev(k,p[1]),ev(k,p[2]),tuple(('k',ev(k,p[3][i])) if i<d else i-d for i in p[4]))
def src(k,e):
    """a source with the reading e at level k (pack)"""
    if e=='s': return 's'
    l,a,b,s=e;d=len(s)
    r=('m',src(l,a),src(l,b),tuple(src(l,x[1]) if x.__class__ is tuple else 's' for x in s),tuple(i if x.__class__ is tuple else d+x for i,x in enumerate(s)))
    for _ in range(l-k): r=('r',r)
    return r
# sources
r=random.Random(3);A=['s'];seen={'s'}
def add(p):
    if p not in seen: seen.add(p);A.append(p)
def words(d,n): return [()] if n==0 else [w+(x,) for w in words(d,n-1) for x in range(d+n-1)]
B=['s',('r','s'),('r',('r','s'))]
for a in B:
    for b in B: add(('m',a,b,(),()))
C=A+B+[('r',x) for x in A if x!='s']
for a in C[:12]:
    add(a)
    for b in C[:12]:
        add(('m',a,b,(),()));add(('r',('m',a,b,(),())))
        for k in B+[('m','s','s',(),())]:
            for w in words(1,1)+words(1,2)+words(1,3): add(('m',a,b,(k,),w))
for _ in range(6000): add(T['rnd'](r,4))
old=len(A)
def deep(n,ra,wl):
    if n<=0: return 's'
    x=r.random()
    if x<ra: return ('r',deep(n-1,ra,wl))
    if x<ra+.08: return 's'
    d=r.randint(1,3);w=tuple(r.randrange(d+k) for k in range(r.randint(0,wl)))
    return ('m',deep(n-1,ra,2),deep(n-2,ra,2),tuple(deep(n-2,ra,2) for _ in range(d)),w)
for _ in range(3000): add(deep(3,.35,7))
for _ in range(3000): add(deep(4,.5,3))
def main():
    t0=time.time();LIM=int(os.environ.get('LIM','2500'))
    G=collections.defaultdict(list);n=0;pk=0;three=0;tot=0
    for p in A:
        for k in (0,1):
            U=rows(k,p)
            if len(U)>LIM: continue
            n+=1;v=comp(p,k);e=ev(k,p);G[tuple(U)].append((v,e))
            q=src(k,e)
            if rows(k,q)!=U or comp(q,k)!=v: pk+=1
            tot+=1;three+=any(len(x)>3 and x[0]==0 and x[3]==3 for x,m in U[1:])
    print('sources',len(A),'(older test',old,'); pairs (source, level) with at most',LIM,'rows',n,'; different tapes',len(G))
    print('tapes with several (source, level)',sum(len(g)>1 for g in G.values()),'; with different values',sum(len({v for v,_ in g})>1 for g in G.values()),'; with different readings',sum(len({e for _,e in g})>1 for g in G.values()))
    print('pack changes rows or value:',pk,'; a row (0,.,.,3,..) after row 0:',three)
    RL=int(os.environ.get('RL','400'));c=0;bad=[];amb=collections.Counter()
    for U,g in sorted(G.items(),key=lambda x:len(x[0])):
        if len(U)>RL: break
        c+=1;R=reads(0,U);amb[len(set(R))]+=1
        if len(R)!=1 or R[0]!=g[0][1]: bad.append((U,R,g))
    print('all readings listed for',c,'tapes with at most',RL,'rows; number of readings:',dict(amb),'; not the reading of the source:',len(bad),'; time',round(time.time()-t0))
    for b in bad[:2]: print(b)
if __name__=='__main__': main()
