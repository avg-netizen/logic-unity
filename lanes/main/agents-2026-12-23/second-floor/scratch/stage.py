# stage.py: THE CALL of the row (b,i,a,k,k+1)/2, k = a+1, after the pair (b,i,a,a+1)/1, over H, the root block at i with names N, base b (m aims), units W.
# Claim: it writes stage(N+(b,i), a, k, m+2) = the root block at k over the longer list of aims (…,b,i,a), and W again: b -> a, i -> k, addresses from the end of the root block on by k-i+2.
import random, collections
from frame import *
from chunks import units3
def lead(N,b,i,j,W,a):
    k=a+1; k0=i+j+1
    f=lambda x: x if x<b else a if x==b else x+(k-i) if x<k0 else x+(k-i)+2
    assert all(x<=b or x==i or x>=k0 for r,l in W for x in r)
    return root(tuple(N)+(b,i),a,k,j+2)+[(tuple(map(f,r)),l) for r,l in W]
def big(b,i,a): return [((b,i,a,a+1),1),((b,i,a,a+1,a+2),2)]
def runits(rng,h,b0,b,i,k,bigs=True):
    W=[]
    for _ in range(rng.randint(0,3)):
        a=k+len(W)
        if bigs and rng.random()<.5: W+=big(b,i,a)
        else: W+=units3(h,b0,b,i,a,[[rng.randint(0,2) for _ in range(rng.randint(0,2))]])
    return W
if __name__=='__main__':
    rng=random.Random(4); c=collections.Counter()
    for _ in range(6000):
        st=(S[:2],0,1,(0,1),2,3,0)
        for step in range(rng.randint(1,6)):
            H,h,b0,N,b,i,j=st; W=runits(rng,h,b0,b,i,i+j+1); T=H+root(N,b,i,j)+W; a=len(T)+1
            if len(T)>90: break
            Z=T+big(b,i,a); c['tests m=%d'%j]+=1
            if not stable(Z): c['not stable']+=1; print('unstable',show(Z)); break
            got=call(Z); want=T+big(b,i,a)[:1]+lead(N,b,i,j,W,a)
            if got!=want or not stable(got): c['bad']+=1; print('BAD',j,show(Z)); break
            if rng.random()<.4: st=(T+big(b,i,a)[:1],h,b0,tuple(N)+(b,i),a,a+1,j+2)   # go on over the longer list
            else: st=(T,h,b0,tuple(N)+(b,),i,a,j+1)
    print(dict(c))
