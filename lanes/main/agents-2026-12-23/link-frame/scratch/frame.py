# frame.py: the call of a pair row over a root block and a list of units, tested on many lists and at several levels.
# Unit d at address k over (b,i): the pair (b,i,k,k+1)/1, then d rows (h,b0,b,k,n,n+1)/3 (n their own address).
# Claim G: if T = H + root(N,b,i,j) + w, the call of T + (b,i,k,k+1)/1 is T + root(N+[b],i,k,j+1) + f(w), f: b -> i, x >= i -> moved to the new start of the units.
import itertools,random,sys
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()):
    from path import S,parse,show,call,rule,stable
def root(N,b,i,j):   # evens and cap of Stages.block
    N=tuple(N)
    return [(N[:m+3]+(b,)+tuple(range(i,i+m+2)),m+3) for m in range(j)]+[(N+(b,)+tuple(range(i,i+j+2)),j+2)]
def units(h,b0,b,i,k,ds):
    P=[]
    for d in ds:
        a=k+len(P); P.append(((b,i,a,a+1),1))
        for _ in range(d):
            n=k+len(P); P.append(((h,b0,b,a,n,n+1),3))
    return P
def grow(H,h,b0,N,b,i,j,ds):
    """H ends before i. Tests the claim for the list ds; gives the next level."""
    k0=i+j+1; W=units(h,b0,b,i,k0,ds); T=H+root(N,b,i,j)+W; k=len(T)+1
    P=T+[((b,i,k,k+1),1)]
    if not stable(P): return 'pair not stable',None
    got=call(P); want=T+root(tuple(N)+(b,),i,k,j+1)+units(h,b0,i,k,k+j+2,ds)
    return (got==want and stable(got)),(T,h,b0,tuple(N)+(b,),i,k,j+1)
if __name__=='__main__':
    B=S[:2]; bad=0; tot=0; deep={}
    for r in range(0,5):
        for ds in itertools.product(range(4),repeat=r):
            st=(B,0,1,(0,1),2,3,0); lists=[ds]
            for lev in range(4):
                H,h,b0,N,b,i,j=st
                ok,nx=grow(H,h,b0,N,b,i,j,ds); tot+=1; deep[lev]=deep.get(lev,0)+1
                if ok is not True:
                    bad+=1; print('FAIL',ds,'level',lev,ok); break
                st=nx
                if len(st[0])>150: break
    print('same list at every level: tests',tot,'per level',deep,'failures',bad)
    random.seed(1); bad=tot=0
    for _ in range(3000):
        st=(B,0,1,(0,1),2,3,0); tr=[]
        for lev in range(random.randint(1,5)):
            ds=[random.randint(0,3) for _ in range(random.randint(0,4))]; tr.append(ds)
            H,h,b0,N,b,i,j=st; ok,nx=grow(H,h,b0,N,b,i,j,ds); tot+=1
            if ok is not True: bad+=1; print('FAIL',tr,ok); break
            st=nx
    print('a new list at every level: tests',tot,'failures',bad)
