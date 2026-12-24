# faces.py: one look at the entries of L. L = F (0,1,2,3,4,5,6,7)/4 (0,1,2,6,7,8)/3; its entries are F and rows (0,1,2,3,4,5,j,j+1)/4.
# Over names h,b0, base b and root at i, such a row in a unit at a, after a row at k that aims at a, is (h,b0,b,i,a,k,n,n+1)/4.
# Unit (r,q): pair at a, r rows aiming at a, then q rows of the new kind, k = the address of the last of the r rows.
# 1. Is a pair after a list of such units answered as in claim G (same list, one level deeper)?
# 2. The call of the new row: if b is the third name of the site, is it the rows b..i-1 again, h -> a, b0 -> k, x >= b -> x+n-b? If b is an aim, is there no copy (rule 2)?
import itertools,random
from frame import *
from rules import copied
def units2(h,b0,b,i,k,ds):
    P=[]
    for r,q in ds:
        a=k+len(P); P.append(((b,i,a,a+1),1))
        for _ in range(r): n=k+len(P); P.append(((h,b0,b,a,n,n+1),3))
        e=k+len(P)-1
        for _ in range(q if r else 0): n=k+len(P); P.append(((h,b0,b,i,a,e,n,n+1),4))
    return P
if __name__=='__main__':
    c=dict(grow=0,growbad=0,first=0,firstbad=0,aim=0,aimbad=0)
    opts=[(r,q) for r in range(3) for q in range(3) if r or not q]
    lists=[ds for n in range(1,4) for ds in itertools.product(opts,repeat=n)]
    random.seed(5); random.shuffle(lists)
    for ds in lists[:300]:
        st=(S[:2],0,1,(0,1),2,3,0)
        for lev in range(3):
            H,h,b0,N,b,i,j=st; k0=i+j+1; T=H+root(N,b,i,j)+units2(h,b0,b,i,k0,ds); k=len(T)+1
            r,q=ds[-1]
            if q:
                assert stable(T); t=T[-1][0]; a,e,n=t[4],t[5],t[6]; Z=T[:-1]
                if len(N)==2:
                    c['first']+=1; f=lambda x: x if x<h else a if x==h else e if x==b0 else x+n-b
                    c['firstbad']+= call(T)!=Z+[(tuple(map(f,rr)),l) for rr,l in Z[b-1:i-1]]
                else: c['aim']+=1; c['aimbad']+= copied(T) is not None
            P=T+[((b,i,k,k+1),1)]
            if not stable(P): c['growbad']+=1; break
            c['grow']+=1; want=T+root(N+(b,),i,k,j+1)+units2(h,b0,i,k,k+j+2,ds)
            if call(P)!=want: c['growbad']+=1; break
            st=(T,h,b0,N+(b,),i,k,j+1)
            if len(T)>90: break
    print(c)
    F=S+parse('2,3,4,5/1 0,1,2,4,5,6/3'); L=F+parse('0,1,2,3,4,5,6,7/4 0,1,2,6,7,8/3')
    for m in (1,2,3):
        X=call(L,want=5+2**m-1); q=len(X)-5; print('entry with',q,'rows: unit list',(1,q),X==S+units2(0,1,2,3,4,[(1,q)]))
