#!/usr/bin/env python3
"""bchk.py: tests of any-base/PROOF.md, B.1 and B.2 (ii), for steps that violate S3. Sources: those of unique-reading/scratch/uread.py.
B.1: each bad row n >= 1 of R_k(p') has a witness on the spine of p': s with s < n < s+|T|, row s with first entry 3, and A'[:s] = R_l(p'') for the source p'' of the proof.
B.2 (ii): if A' has a bad row n, then A'[:n] is no tape R_c(a): all readings of A'[:n] are listed, for n <= RL.
Also the tests of uread.py (one reading, one value) for each step."""
import sys,os
S=os.path.dirname(os.path.abspath(__file__));f=os.path.join(S,'../../unique-reading/scratch/uread.py');src=open(f).read()
st=((3,4,5,6),1)
def nd(a,b): return ((0,1,2,a,b,b+1),3)
def bk(a,b): return ((3,4,a,b,b+1),2)
FAM={
 'bad0':[st,nd(3,6)],
 # T repeats its own beginning after a bad row
 'self':[st,nd(3,6),st,nd(3,6)],
 # after a bad row the four rows of Bl for the place 5 and |T| = 6
 'mim':[st,nd(3,11),bk(5,11),nd(5,12),((3,4,5,11,13,14),3),nd(5,14)],
 # a bad row, then the first rows of F
 'seed':[st,nd(3,6),((0,1,2,3,4,5),3),((3,4,5,6),1),((3,4,5,6,7),2)],
 'one3':[((3,),1),nd(3,3),nd(3,4),nd(3,5)],
 'zero':[((3,4,5,6),1),((0,1,2,3),0),((0,0,0,3),3)]}
hook='''
def _bl(j,k): return Bl([],j,k)
def _T(k,j,n=%r):
    if k==0: return up(5,j-5,FAM[n])
    A=_T(k-1,j);n1=len(A)
    return list(A)+_bl(j,j+n1)+[((3,4,j,j+n1+2,j+n1+4,j+n1+5),3),node(j,j+n1+5)]
_T=lru_cache(None)(_T);Tb=_T;T['T']=_T
'''
key='Tb=lru_cache(None)(Tb)\n';assert src.count(key)==1
for name in (sys.argv[1:] or FAM):
    g={'__file__':f,'__name__':'x','FAM':FAM};sys.argv=['uread.py']
    exec(compile(src.replace(key,key+hook%name),f,'exec'),g)
    rows,reads,A=g['rows'],g['reads'],g['A'];t=len(FAM[name]);LIM=int(os.environ.get('LIM','500'));RL=int(os.environ.get('RL','130'))
    bad=lambda r:len(r[0])>3 and r[0][0]==0 and r[0][3]==3
    def spine(k,p):
        """(l,p'') for each place where the proof of B.1 finds a base or a kid"""
        while p[0]=='r': k,p=k+1,p[1]
        if p=='s': return
        yield from spine(k,p[1])
        yield k,p[1]
        d=len(p[3])
        for r,x in enumerate(p[4]):
            if x<d: yield k,('m',p[1],p[2],p[3],p[4][:r])
    n1=n2=e1=e2=0;seen=set()
    for p in A:
        for k in (0,1):
            U=rows(k,p)
            if len(U)>LIM or tuple(U) in seen: continue
            seen.add(tuple(U));bs=[n for n in range(1,len(U)) if bad(U[n])]
            ss=[]
            for l,q in spine(k,p):
                P=rows(l,q);s=len(P)
                if U[:s]!=P or U[s][0][0]!=3: e1+=1
                ss.append(s)
            for n in bs:
                n1+=1;e1+=not any(s<n<s+t for s in ss)
                if n<=RL: n2+=1;e2+=bool(reads(0,tuple(U[:n])))
    amb=0;c=0
    for U in seen:
        if len(U)<=RL: c+=1;amb+=len(set(reads(0,U)))!=1
    print(name,'tapes',len(seen),'bad rows',n1,'B.1 fails',e1,'; B.2 beginnings tested',n2,'fails',e2,'; tapes read in all ways',c,'not exactly one reading',amb,flush=True)
