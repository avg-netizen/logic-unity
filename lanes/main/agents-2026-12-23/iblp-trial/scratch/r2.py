"""r2.py seed seconds: law (R2) at every tape of random walks: y short, a point of a medium or long row z with step>=2: min A_z is not in [p(y),lim(y)]"""
import time; from inv import *; from sep import AA,kind
def R2(t):
    for z in range(4,len(t[0])+1):
        b,l=AA(t,z)
        if l<2 or kind(b,l)=='short': continue
        for y in b[:-1]:
            if y<4: continue
            c,j=AA(t,y)
            if kind(c,j)=='short' and c[-j-1]<=b[0]<=c[-j]: yield z,b,l,y,c,j
if __name__=='__main__':
    t=T((0,1,2,3,4,5),(0,1,2,3,5,6),(0,1,2,3,5,6,7),(3,5,6,7,8),(0,1,2,3,6,7,8,9),(0,1,2,3,5,6,7,8,9,10),(6,7,8,9,10,11)); t=(t[0],t[1][:3]+(2,)+t[1][4:])
    q=tcall(t,1)[0]; print(sh(t),'->',sh(q),list(R2(q)))
    rng=random.Random(int(sys.argv[1])); cnt=collections.Counter(); first=None; t0=time.time()
    while time.time()-t0<float(sys.argv[2]):
        nm,x=rng.choice((('D',DD),('p_start',B.P_START),('p_init',B.P_INIT))); w0=rng.choice((.03,.1,.3))
        for k in range(1500):
            c=B.case(x)
            if c=='zero': break
            m=1 if c!='limit' else 0 if rng.random()<w0 else rng.choice((1,1,2))
            w=tcall(x,m)[0]
            if len(w[0])>120:
                if c=='limit': w=tcall(x,0)[0]
                else: break
            x=w; cnt[nm,'tapes']+=1
            for r in R2(x):
                cnt[nm,'R2 fails']+=1
                if first is None or r[0]<first[0][0]: first=(r,nm,sh((x[0][:r[0]],x[1][:r[0]])))
                break
    print(dict(cnt)); print(first)
