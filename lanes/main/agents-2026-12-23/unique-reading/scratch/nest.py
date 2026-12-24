#!/usr/bin/env python3
"""nest.py: Lemma 6 of PROOF.md (no other beginning), on the tapes of uread.py: for a tape U = R_0(p), the places i and levels l such that U|i is a tape R_l(.) and U begins with U|i, T_l, Bl_{U|i} are exactly the places on the spine of p.
Also Lemma 3 (first rows): after such a beginning the next row starts with 0, and the first piece Q ends at the first row with an entry 3 (or at the end of U)."""
import os,sys
import uread as u
LIM=int(os.environ.get('LIM','400'));n=st=0;bad=[];q3=0
seen=set()
def spine(e):
    out=set()
    while e!='s':
        l,a,b,s=e;out.add((len(u.rows(l,u.src(l,a))),l,len(u.rows(l,u.src(l,b)))));e=a
    return out
for p in u.A:
    U=u.rows(0,p)
    if len(U)>LIM or tuple(U) in seen: continue
    seen.add(tuple(U));n+=1;sp=spine(u.ev(0,p));fd=set()
    for i in range(5,len(U)):
        if U[i][0][:2]!=(3,4): continue
        P=U[:i];j=i+4
        for l in range(0,12):
            t=u.Tb(l,j);H=t+u.Bl(P,j,j+len(t))
            if len(H)>len(U)-i: break
            if U[i:i+len(H)]==H and u.reads(l,tuple(P)):
                Z=U[i+len(H):];m=next((x for x,r in enumerate(Z) if 3 in r[0]),len(Z));fd.add((i,l,m))
    st+=len(fd)
    if fd!=sp: bad.append((p,sp,fd))
print('tapes',n,'; beginnings',st,'; not exactly the spine',len(bad),bad[:1])
