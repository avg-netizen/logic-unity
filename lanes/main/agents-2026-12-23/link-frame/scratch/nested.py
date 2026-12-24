# nested.py: 1. the call of a node row (h,b0,b,k,n,n+1)/3 writes the rows b0 .. b-1 again, h -> k, x >= b0 -> x+n-b0 (not a limit row).
# 2. claim G of frame.py at the nested sites that arise.
import random
from frame import *
def act(h,b0,n,k,P): return [(tuple(x if x<h else k if x==h else x+n-b0 for x in r),l) for r,l in P]
random.seed(7); n1=n2=bad=0; kinds={}
for _ in range(1500):
    st=(S[:2],0,1,(0,1),2,3,0)
    for lev in range(random.randint(1,3)):
        ds=[random.randint(0,2) for _ in range(random.randint(0,3))]
        H,h,b0,N,b,i,j=st; ok,nx=grow(H,h,b0,N,b,i,j,ds); bad+=ok is not True; n2+=1
        if len(nx[0])>60: break
        st=nx
        # nested: a list ending in a unit with a node, call the node
        H,h,b0,N,b,i,j=st
        if random.random()<.6:
            ds=[random.randint(0,2) for _ in range(random.randint(0,2))]+[random.randint(1,2)]
            T=H+root(N,b,i,j)+units(h,b0,b,i,i+j+1,ds); k=[r for r in T if len(r[0])==4 and r[0][:2]==(b,i)][-1][0][2]
            Z=T[:-1]; n=len(T); assert T[-1]==((h,b0,b,k,n,n+1),3)
            limit=(h,b0,b)==(0,1,2); n1+=1; kinds[(h==0,limit)]=kinds.get((h==0,limit),0)+1
            if limit: ok=rule(T)==4
            else:
                got=call(T); ok=rule(T)==5 and got==Z+act(h,b0,n,k,Z[b0-1:b-1]) and stable(got)
            if not ok: bad+=1; print('FAIL node',show(T)[-120:])
            if limit or len(got)>70: break
            # the new site: h'=k, b0'=n, c'=n+(c-b0); c = first base of this site
            c=N[2] if len(N)>2 else b
            st=(got+[],k,n,(k,n),n+c-b0,len(got)+1,0)
print('growth tests',n2,'node calls',n1,'(site at the start, limit row):',kinds,'failures',bad)
