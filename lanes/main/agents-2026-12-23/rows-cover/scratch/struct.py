#!/usr/bin/env python3
"""struct.py: is the forest that skel.py reads from the rows the one of the recursion S of PROOF.md? All canonical tapes of names.txt (or, with an argument, all sources of uread.A with that many rows at most: which non-canonical ones differ)."""
import sys,skel
from skel import forest,rows
def pads(l): # rows of T_l after the first: N, then B N C N for the level 0, and C N B N C N ... as found: B N C N (C N B N C N)...
    out=['N','B','N','C','N']
    for _ in range(l): out+=['C','N','B','N','C','N']
    return [(x,[]) for x in out]
def content(k,p): return [('AN',[('B',[('AB',[]),('NB',[])])])]+pieces(k,p)
def pieces(k,p):
    if p=='s': return []
    if p[0]=='r': return pieces(k+1,p[1])
    _,a,b,K,w=p;d=len(K);ev=[];top=[]
    for i,x in enumerate(w):
        if x<d: e=('AN'+'k',pads(k)+[('N',content(k,K[x]))]);top.append(e)
        else: e=('N',[]);ev[x-d][1].append(e)
        ev.append(e)
    return pieces(k,a)+[('AN',pads(k)+[('NC',content(k,a)),('NB',content(k,b))]+top)]
def tree(U):
    keep,par,lab,dr=forest(U);T=[(l,[]) for l in lab];roots=[]
    for i,p in enumerate(par): (T[p][1] if p>=0 else roots).append(T[i])
    return roots
if __name__=='__main__':
    n=bad=0
    for l in open('names.txt'):
        q=eval(l.split(' ',1)[1],{'s':'s'});n+=1
        if tree(rows(0,q))!=[('N',content(0,q))]:
            bad+=1
            if bad<4: print('differs',q)
    print('tapes',n,'differences',bad)
