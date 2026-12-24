# Pieces, kid rows and link rows (rows-cover-models/NOTE.md, "The relation") on small tapes.
import sys
sys.path.insert(0,sys.argv[1]); from defs import *
def kinds(U):
    R={i:x for i,(x,l) in enumerate(U,1)}; n=len(U)
    sh=lambda i:0 if R[i][0]==0 else 1 if len(R[i])<=4 else 2 if len(R[i])==5 else 3
    nm=lambda i:R[i][3] if sh(i)==0 else R[i][2] if R[i][2]<i else R[i][1]
    P=range(4,n+1); item=[i for i in P if sh(i)==1 and nm(i)>=3 and sh(nm(i))==0 and i<n and sh(i+1)==0]
    kid=[i for i in item if any(R[k][0]==i for k in P if k>i)]; piece=[i for i in item if i not in kid]
    link=[]
    for i in P:
        if sh(i)==0 and i>4:
            a=nm(i)
            if a<4 or sh(a)!=1 or any(nm(k)==a and sh(k)==sh(i) and k+1<=n and R[k+1][0]==a for k in P if k<i): link.append(i)
    return piece,kid,link,[i for i in piece if nm(i)==4]
s=S; a=M(s,s,[],[]); b=M(s,s,[s],[0,1])
for name,p in [('s',s),('move s s',a),('move s s (s) 01',b),('move (move s s) s',M(a,s,[],[])),('move s (move s s)',M(s,a,[],[])),('raise(move s s)',R(a)),('move (move s s) s (s) 01',M(a,s,[s],[0,1])),('move s s (move s s) 0',M(s,s,[a],[0]))]:
    c=canon(p); U=prt(p); pc,k,l,root=kinds(U)
    print('%-26s canonical itself %-5s rows %3d pieces %s kid rows %s links %s; pieces naming row 4 %s'%(name,c==p,len(U),pc,k,l,root))
# "One piece for each move, copies included": the first rows of the pieces, computed from the term
import random
def pcs(k,p):
    if p==S: return []
    if p[0]=='r': return pcs(k+1,p[1])
    _,p0,q0,K,w=p; d=len(K); P=RR(k,p0);Q=RR(k,q0); lt=len(T(k,5)); a,b=pcs(k,p0),pcs(k,q0); lp=len(P); out=list(a); kid=[]
    def L_(j): return [x-4+j+lt+4 for x in a]+[x-4+j+lt+4+lp for x in b]
    j=4+lp; out+= [j]+L_(j); at=j+lt+4+lp+len(Q)
    for x in w:
        if x<d: kid.append(at); out+=L_(at); at+=lt+4+lp+len(Q); out+=[y-4+at for y in pcs(k,K[x])]; at+=len(RR(k,K[x]))
        else: at+=1
    return out
r=random.Random(1); n=0; seen=set()
def rp(d):
    if d==0 or r.random()<.2: return S
    if r.random()<.25: return R(rp(d-1))
    K=[rp(d-1) for _ in range(r.choice([0,1,1,2]))]; m=r.randint(0,3) if K else 0
    return M(rp(d-1),rp(d-1),K,[r.randint(0,len(K)+i-1) for i in range(m)])
for _ in range(1500):
    p=canon(rp(3))
    if p in seen or len(RR(0,p))>1500: continue
    seen.add(p); assert kinds(prt(p))[0]==sorted(pcs(0,p)),p; n+=1
print('pieces = one for each move, copies included:',n,'canonical terms, no exception')
