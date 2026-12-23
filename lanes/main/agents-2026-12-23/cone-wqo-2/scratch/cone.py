import random,sys
from bp import base,copied,case,M,fe,ap
def rootkd(n):
    if n<=2:return ('B',)
    if n==3:return ('R',)
    if n==4:return('N',3)
    if n==5:return('K',4)
    if n==6:return('F',5)
    if n==7:return('K',6)
    if n==8:return('N',6)
    if n==9:return('K',4)
    if n%2==0:return('N',9)
    if n%6==5:return('F',9)
    return('S',9,n-2)
def pt(g,n):
    k=g[n]
    return {'B':n-1,'R':2,'V':n-1}.get(k[0]) if k[0] in 'BRV' else k[-1]
def row(g,n):
    k=g[n];c=k[0]
    if c=='B':return((0,1,2),1) if n==1 else((0,1,2,3),1)
    if c=='R':return((0,1,2,n,n+1),2)
    if c=='N':return((0,1,2,k[1],n,n+1),3)
    if c=='K':return((pt(g,k[1]),k[1],n,n+1),1)
    if c=='F':z=k[1];return((pt(g,pt(g,z)),pt(g,z),z,n,n+1),2)
    if c=='S':t,z=k[1:];return((pt(g,pt(g,t)),pt(g,t),t,z,n,n+1),3)
def fam(n):
    g=[None]+[rootkd(i) for i in range(1,17+6*n)]
    return tuple(row(g,i) for i in range(1,17+6*n))
def E(p,m):
    t=p[-1][0];a=fe(t,3);q=p[:-1]
    for _ in range(m):
        q=copied(q+(((a,len(q)+1,len(q)+2),1),))
        if q is None:return None
    return q
def step(p,j):
    c=case(p)
    if c in('del','successor'):return p[:-1]
    if c=='M':return M(p)
    if c=='limit':return E(p,j+1)
def kind(P):
    # shape string
    s=[]
    for i,(r,l) in enumerate(P,1):
        if i<=2:s.append('B');continue
        L=len(r)
        if r[:3]==(0,1,2) and L==5:s.append('R')
        elif r[:3]==(0,1,2) and L==6:s.append('N%d'%r[3])
        elif L==4:s.append('K%d'%r[1])
        elif L==5:s.append('F%d'%r[2])
        elif L==6:s.append('S%d,%d'%(r[2],r[3]))
        elif L==7:s.append('V')
    return ' '.join(s)
