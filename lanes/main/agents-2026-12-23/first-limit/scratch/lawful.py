"""All lawful blocks (kinds of FastShape) with few rows: calls and rows to the first limit tape."""
import sys
from model import *
def pt(g,n):
    k=g[n]
    return {'B':n-1,'R':2}.get(k[0]) if k[0] in 'BR' else (n-1 if k[0]=='V' else k[-1])
def row(g,n):
    k=g[n]
    if n==1: return ((0,1,2),1)
    if n==2: return ((0,1,2,3),1)
    if k[0]=='R': return ((0,1,2,n,n+1),2)
    if k[0]=='N': return ((0,1,2,k[1],n,n+1),3)
    if k[0]=='K': b=k[1]; return ((pt(g,b),b,n,n+1),1)
    if k[0]=='F': z=k[1]; y=pt(g,z); return ((pt(g,y),y,z,n,n+1),2)
    if k[0]=='S': t,z=k[1:]; y=pt(g,t); return ((pt(g,y),y,t,z,n,n+1),3)
    z=n-2; t=pt(g,z); y=pt(g,t); return ((pt(g,y),y,t,z,n-1,n,n+1),3)
def link(k): return k[-1] if k[0] in 'NKFS' else None
def thru(k): return k[-1] if k[0] in 'NS' else None
def spine(g,q):
    o=set()
    while True:
        o.add(q); k=g[q]
        if k[0]=='F': o.add(k[1]); return o
        r=thru(k)
        if r is None: return o
        q=r
def tops(g,q):
    o=set()
    while True:
        k=g[q]
        if k[0]=='F': o.add(k[1])
        r=link(k)
        if r is None: return o
        q=r
def over(g,b,n): return all(b<=pt(g,i) for i in range(b+1,n))
def key(g,t): return g[t][0]=='K' and g[g[t][1]][0]!='F'
def free(g,a,n):
    if g[a][0]=='V': return False
    if g[a][0]=='K' and g[g[a][1]][0]=='F': return False
    if g[a][0]=='S' and a+1<n and g[a+1][0]=='V': return False
    sp=spine(g,a)
    return all(a<=pt(g,i) or (pt(g,i) in sp and g[i][0]!='K') for i in range(a+1,n))
def law(g,n,k):
    if k[0]=='N': a=k[1]; return free(g,a,n)
    if k[0]=='K':
        b=k[1]
        return g[b][0] in 'NFS' and over(g,b,n) and (g[b][0]!='F' or n==b+1) and (b+1>=n or g[b+1][0]!='V')
    if k[0]=='F': z=k[1]; return key(g,z) and over(g,z,n)
    if k[0]=='S': t,z=k[1:]; return key(g,t) and over(g,t,n) and t in tops(g,z) and free(g,z,n)
    return n>=5 and g[n-1][0]=='S' and g[n-1][2]==n-2 and g[n-2][0]=='F' and g[n-1][1]==g[n-2][1]
def exts(g):
    n=len(g)
    c=[('N',a) for a in range(3,n)]+[('K',a) for a in range(3,n)]+[('F',a) for a in range(3,n)]+[('S',t,z) for t in range(3,n) for z in range(t+1,n)]+[('V',)]
    return [g+(k,) for k in c if law(g,n,k)]
def tape(g): return tuple(row(g,n) for n in range(1,len(g)))
def run(p,cap=100000):
    n=0
    while case(p)=='M':
        p=M(p); n+=1
    return n,p
if __name__=='__main__':
    lev=[(None,('B',),('B',),('R',))]
    for r in range(4,int(sys.argv[1])+1):
        lev=[h for g in lev for h in exts(g)]
        bc=(0,None);bl=(0,None)
        for g in lev:
            c,q=run(tape(g))
            if c>bc[0]: bc=(c,g)
            if len(q)>bl[0]: bl=(len(q),g)
        print(r,len(lev),'calls',bc[0],bc[1] and bc[1][4:],'end',bl[0],bl[1][4:],flush=True)
