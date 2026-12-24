#!/usr/bin/env python3
"""skel.py: the relation of rows of PROOF.md, computed from the rows of a tape alone. Writes tapes.txt (one tape per line, in the order of the values: number, rows kept, for each: parent, label, direct) for incl.cpp, and terms.txt (the terms theta, for termemb in incl2.cpp).
Row i (the stem left out) has the place i+4.
name(i): the fourth entry if the row begins with 0, else the largest of the first three entries that is < i+4.   shape: N begins with 0; A, B, C: 4, 5, 6 entries.
piece: a row A that names a row N and is followed by a row N that names it. kid piece i: some later row N names i and is followed by a row whose first entry is the place i.
section, first form: the rows after s as long as they name places >= s+4. A kid piece, with its section, is then put in the section of the last piece before it with the same parent that is no kid piece.
repeated rows: in a kid piece the rows N that name rows B or C, with their sections; they are left out.
label: A (kid or not, names N or B), B, C, N naming B, N naming C, N naming A or N.   direct: B, C, N naming B or C."""
import sys,os,functools,random
ARGV=list(sys.argv)
S=os.path.dirname(os.path.abspath(__file__));sys.path.insert(0,os.path.join(S,'../../unique-reading/scratch'))
import uread as u
T=u.T;ecmp,canon,comp,emb=T['ecmp'],T['canon'],T['comp'],T['emb'];rows=u.rows
OFF=os.environ.get('OFF','') # leave out one clause: names, direct, kid, drop
def forest(U):
    n=len(U);sh=[];nm=[];par=[];st=[]
    for i,(r,m) in enumerate(U):
        sh.append('N' if r[0]==0 else ' ABC'[len(r)-3])
        a=r[3] if r[0]==0 else max(x for x in r[:3] if x<i+4)
        while st and a<st[-1]+4: st.pop()
        nm.append(a-4);par.append(st[-1] if st else -1);st.append(i)
    kid=[False]*n
    for i in range(n-1):
        a=nm[i]
        if sh[i]=='N' and a>=0 and sh[a]=='A' and U[i+1][0][0]==a+4: kid[a]=True
    last={};new=list(par)
    for i in range(n):
        if sh[i]=='A' and sh[nm[i]]=='N' and i+1<n and sh[i+1]=='N' and nm[i+1]==i:
            if kid[i] and OFF!='kid': new[i]=last[par[i]]
            else: last[par[i]]=i
    lab=[];dr=[];drop=[]
    for i in range(n):
        s=sh[i];x=sh[nm[i]] if nm[i]>=0 else '-'
        l=s+x+('k' if kid[i] else '') if s=='A' else s if s in 'BC' else 'N'+x if x in 'BC' else 'N'
        d=OFF!='direct' and l in('B','C','NB','NC')
        lab.append(l if OFF!='names' else s);dr.append(d)
        drop.append(OFF!='drop' and ((new[i]>=0 and drop[new[i]]) or (l in('NB','NC') and new[i]>=0 and kid[new[i]])))
    keep=[i for i in range(n) if not drop[i]];pos={i:k for k,i in enumerate(keep)}
    return keep,[pos[new[i]] if new[i]>=0 else -1 for i in keep],[lab[i] for i in keep],[dr[i] for i in keep]
LAB=['N','A','AN','ANk','AB','B','C','NB','NC']
# the terms theta: ('s',) | (label, x, y, z); labels 3 raise, 2 move, 1 kid block (kid, links, rest), 0 link (links to it, rest)
Z=('a',0);SE=('a',2)
def links(ch,i): # forest of the links to the event i: list of children
    t=Z
    for c in reversed(ch.get(i,[])): t=('b',0,links(ch,c),t,Z)
    return t
@functools.lru_cache(None)
def theta(p):
    if p=='s': return SE
    if p[0]=='r':
        t=theta(p[1]);return t if t==SE else ('b',3,Z,Z,t)
    _,a,b,K,w=p;d=len(K);ch={}
    for i,x in enumerate(w):
        if x>=d: ch.setdefault(x-d,[]).append(i)
    r=Z
    for i in reversed([i for i,x in enumerate(w) if x<d]): r=('b',1,theta(K[w[i]]),links(ch,i),r)
    return ('b',2,theta(a),theta(b),r)
def nodes(t):
    out=[]
    def go(t):
        k=len(out);out.append(None)
        if t[0]=='a': out[k]=(10+t[1],-1,-1,-1)
        else:
            c=[go(x) for x in t[2:]];out[k]=(t[1],*c)
        return k
    go(t);return out
OUT=os.environ.get('OUT','')
def write(L,cls=None):
    with open(OUT+'tapes.txt','w') as f, open(OUT+'terms.txt','w') as h, open(OUT+'names.txt','w') as g:
        for k,q in enumerate(L):
            U=rows(0,q);keep,par,lab,dr=forest(U)
            f.write(f"{cls[k] if cls else k} {len(keep)} "+' '.join(f"{p} {LAB.index(l)} {int(d)}" for p,l,d in zip(par,lab,dr))+'\n');g.write(f"{k} {q}\n")
            N=nodes(theta(q));h.write(f"{len(N)} "+' '.join(' '.join(map(str,x)) for x in N)+'\n')
if __name__=='__main__' and len(ARGV)>1 and ARGV[1]=='show':
    q=eval(ARGV[2]);U=rows(0,q);keep,par,lab,dr=forest(U);dep=[]
    for k,i in enumerate(keep): dep.append(0 if par[k]<0 else dep[par[k]]+1);print(f"{i:3d} {'  '*dep[-1]}{U[i][0]};{U[i][1]}  {lab[k]}")
elif __name__=='__main__':
    LIM=int(os.environ.get('LIM','200'));seen={}
    # more canonical sources: exponents and several kids over small pieces
    r=random.Random(5);A=list(u.A)
    base=['s',('m','s','s',(),()),('r',('m','s','s',(),())),('m','s','s',('s',),(0,)),('m','s',('m','s','s',(),()),(),()),('m',('m','s','s',(),()),'s',(),()),('m','s','s',(('m','s','s',(),()),),(0,))]
    for _ in range(int(os.environ.get('MORE','4000'))):
        d=r.randint(1,3);w=tuple(r.randrange(d+k) for k in range(r.randint(1,6)))
        q=('m',r.choice(base),r.choice(base),tuple(r.choice(base) for _ in range(d)),w)
        if r.random()<.2: q=('r',q)
        if r.random()<.2: q=('m',q,r.choice(base),(),())
        A.append(q)
    ALL=int(os.environ.get('ALLTAPES','0')) # all recognized tapes, not only the canonical ones; one source for each tape
    if ALL: r.shuffle(A);A=A[:ALL];had=set()
    for p in A:
        q=p if ALL else canon(p)
        if ALL and q not in seen:
            key=repr(rows(0,q))
            if key in had: continue
            had.add(key)
        if q not in seen and len(rows(0,q))<=LIM: seen[q]=comp(q,0)
    L=sorted(seen,key=functools.cmp_to_key(lambda a,b:ecmp(seen[a],seen[b])))
    cls=[0]
    for a,b in zip(L,L[1:]): cls.append(cls[-1]+(ecmp(seen[a],seen[b])!=0))
    print('values',cls[-1]+1);write(L,cls);print('canonical tapes',len(L),'with at most',LIM,'rows')
