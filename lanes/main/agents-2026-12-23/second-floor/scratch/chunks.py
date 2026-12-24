# chunks.py: the two missing pieces, tested on lists of units with chunks, at the start and at nested sites.
# Names h,b0,b,i. chunk q at n in the unit at a: the row (h,b0,b,a,n,n+1)/3 and q rows (h,b0,b,i,a,n,m,m+1)/4, m their own address.
# unit qs at a: the pair (b,i,a,a+1)/1 and the chunks of qs.
# A. growth: a pair after root block and units writes the root block one level deeper and the same units again.
# B. call of the last row (h,b0,b,i,a,k,n,n+1)/4: if b = c it writes the rows b..i-1 again (h -> a, b0 -> k, x >= b -> x+n-b);
#    if b > c the row at address b has an entry q with c <= q < b, and there is no copy.
import random
from frame import *
from rules import copied
def chunk(h,b0,b,i,a,n,q): return [((h,b0,b,a,n,n+1),3)]+[((h,b0,b,i,a,n,m,m+1),4) for m in range(n+1,n+1+q)]
def units3(h,b0,b,i,k,us):
    P=[]
    for qs in us:
        a=k+len(P); P.append(((b,i,a,a+1),1))
        for q in qs: P+=chunk(h,b0,b,i,a,k+len(P),q)
    return P
if __name__=='__main__':
    random.seed(11); c=dict(growth=0,first=0,first_nested=0,aim=0,aim_nested=0,sites=0,bad=0)
    def bad(*z): c['bad']+=1; print('FAIL',*z)
    for _ in range(4000):
        st=(S[:2],0,1,(0,1),2,3,0); nested=False
        for step in range(random.randint(1,6)):
            H,h,b0,N,b,i,j=st; first=len(N)==2
            us=[[random.randint(0,2) for _ in range(random.randint(0,2))] for _ in range(random.randint(0,3))]
            T=H+root(N,b,i,j)+units3(h,b0,b,i,i+j+1,us); k=len(T)+1
            if len(T)>80: break
            if not stable(T): bad('not stable',us); break
            t,l=T[-1]
            if l==4 and len(t)==8 and t[:4]==(h,b0,b,i) and us and us[-1]:
                a,e,n=t[4:7]; Z=T[:-1]
                if first:
                    f=lambda x: x if x<h else a if x==h else e if x==b0 else x+n-b
                    new=[(tuple(map(f,rr)),ll) for rr,ll in Z[b-1:i-1]]; got=call(T); c['first_nested' if nested else 'first']+=1
                    if got!=Z+new or not stable(got): bad('first',us); break
                    if random.random()<.5:   # go on at the new site a, e, n
                        st=(got,a,e,(a,e),n,len(got)+1,0); nested=True; c['sites']+=1; continue
                else:
                    q=Z[b-1][0][-3]; c['aim_nested' if nested else 'aim']+=1
                    if not(N[2]<=q<b) or copied(T) is not None: bad('aim',us); break
            P=T+[((b,i,k,k+1),1)]; c['growth']+=1
            want=T+root(N+(b,),i,k,j+1)+units3(h,b0,i,k,k+j+2,us)
            if not stable(P) or call(P)!=want: bad('growth',us); break
            st=(T,h,b0,N+(b,),i,k,j+1)
    print(c)
