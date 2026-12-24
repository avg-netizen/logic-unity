#!/usr/bin/env python3
"""gen.py: canonical Mixed tapes as forests of rows, for incl.cpp. Sources: those of unique-reading/scratch/uread.py.
Row i has the place i+4 (the stem left out). The row i names the place a(i): its fourth entry if it begins with 0, else the largest of its first three entries that is less than i+4.
The section of row s: the rows after s as long as they name places >= s+4. The parent of row i is the last s < i whose section contains i; so the sections form a forest in preorder.
Output: one tape per line: rank  number of rows  then for each row parent label."""
import sys,os,functools
ARGV=list(sys.argv)
S=os.path.dirname(os.path.abspath(__file__));sys.path.insert(0,os.path.join(S,'../../unique-reading/scratch'))
import uread as u
T=u.T;ecmp=T['ecmp'];canon=T['canon'];comp=T['comp']
NAMED=int(os.environ.get('NAMED','0'))
LIM=int(os.environ.get('LIM','200'))
HEAD=int(os.environ.get('HEAD','0'))
KID=int(os.environ.get('KID','0'))
def anchors(U):
    """KID=1: a kid piece is a row (x,y,j,j+1) at the place j with a later row (0,1,2,j,..) that is itself followed by a row that begins with j (the copy of the kid). It is put in the section of the last piece before it, with the same section, that is no kid piece."""
    par,lab=anchors0(U)
    if not KID: return par,lab
    n=len(U);kid=[False]*n
    for i in range(n-1):
        r=U[i][0]
        if r[0]==0 and U[i+1][0][0]==r[3] and r[3]>4 and len(U[r[3]-4][0])==4 and U[r[3]-4][0][2]==r[3]: kid[r[3]-4]=True
    last={}
    new=list(par)
    for i in range(n):
        r=U[i][0]
        if r[0] and len(r)==4 and r[2]==i+4 and not (U[i+1][0][0]):  continue_=False
        else: continue
        if kid[i]: new[i]=last[par[i]]
        else: last[par[i]]=i
    return new,[l+((kid[i],) if KID else ()) if isinstance(l[0],tuple) else (l,None,kid[i]) for i,l in enumerate(lab)]
def anchors0(U):
    par=[];lab=[];st=[]
    for i,(r,m) in enumerate(U):
        a=r[3] if r[0]==0 else max(x for x in r[:3] if x<i+4)
        while st and a<st[-1]+4: st.pop()
        par.append(st[-1] if st else -1);st.append(i);lab.append((1 if r[0] else 0,len(r),m))
    if NAMED: # the shape of the row that is named, too
        sh=list(lab)
        for i,(r,m) in enumerate(U):
            a=r[3] if r[0]==0 else max(x for x in r[:3] if x<i+4)
            lab[i]=(sh[i],sh[a-4] if a>3 else None)
    return par,lab
def contiguous(par):
    st=[]
    for i,p in enumerate(par):
        while st and st[-1]!=p: st.pop()
        if not st and p!=-1: return False
        st.append(i)
    return True
if __name__=='__main__':
    seen={}
    for p in u.A:
        q=canon(p)
        if q in seen: continue
        U=u.rows(0,q)
        if len(U)<=LIM: seen[q]=(comp(q,0),U)
    L=sorted(seen,key=functools.cmp_to_key(lambda a,b:ecmp(seen[a][0],seen[b][0])))
    print(len(L),file=sys.stderr);nc=0;labs={}
    with open('tapes.txt','w') as f, open('names.txt','w') as g:
        for k,q in enumerate(L):
            U=seen[q][1];par,lab=anchors(U)
            assert all(p<i for i,p in enumerate(par))
            nc+=not contiguous(par)
            for l in lab: labs.setdefault(l,len(labs))
            dr=[(l[0] if NAMED else l) in ((1,5,2),(1,6,3)) or (HEAD and l[0]==(0,6,3) and l[1] in ((1,5,2),(1,6,3))) for l in lab]

            f.write(f"{k} {len(U)} "+' '.join(f"{p} {labs[l]} {int(d)}" for p,l,d in zip(par,lab,dr))+'\n');g.write(f"{k} {q}\n")
    print('canonical tapes',len(L),'not in preorder',nc,'labels',labs)
