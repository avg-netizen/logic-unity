"""c1.py seed seconds cap: the case left in the copy step of (R2).  Control row n (every row with rule M), z in [p(n),lim(n)) medium or long, step>=2, min z < min n <= y0=a_k < p(n), y0 a point of z, y0'=a_{k+l} short:
where is min z relative to P'=p(y0'), L'=lim(y0')?   Also: short rows y0 in the copied part whose copy has a nonempty chain: where is min n; is some medium or long row z>y0 of the copied part having y0 as a point?"""
import time; from inv import *; from sep import AA,kind
def chain(K,y,f=lambda v:v):
    c,j,_=K[y]; P,L=f(c[-j-1]),f(c[-j]); x=K[L][0][-2] if L>P else P; u=[]
    while x>P: u.append(x); x=K[x][0][-2]
    return u
if __name__=='__main__':
    seed,sec,cap=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]); rng=random.Random(seed); t0=time.time(); c0=collections.Counter(); ex={}
    while time.time()-t0<sec:
        t=rng.choice((DD,DD,B.P_START,B.P_INIT)); w=rng.choice((.03,.1,.3))
        for s in range(3000):
            c=B.case(t)
            if c=='zero': break
            if c=='M':
                N=len(t[0]); K={0:((0,),1,'')}
                for r in range(1,N+1): a,l=AA(t,r); K[r]=(a,l,kind(a,l))
                a,l,kd=K[N]; k=len(a)-l; p=a[k-1]; lim=a[k]; F={a[i]:a[i+l] for i in range(k-1)}
                f=lambda v:v if v<a[0] else v+N-p if v>=p else F[v]
                for z in range(p,lim):
                    b,e,kz=K[z]
                    if e<2 or kz=='short': continue
                    if b[0]<a[0]:
                        for y0 in b[:-1]:
                            if a[0]<=y0<p and F[y0]>3 and K[F[y0]][2]=='short':
                                d,j,_=K[F[y0]]; P,L=d[-j-1],d[-j]; m=b[0]
                                k1=('c1','n '+kd,'min z '+('<P' if m<P else '=P' if m==P else '=L' if m==L else '>L' if m>L else 'between')); c0[k1]+=1
                                if k1 not in ex or N<ex[k1][0]: ex[k1]=(N,sh(t)[-300:],'z',z,'y0',y0,"y0'",F[y0])
                for y in range(max(p,4),lim):
                    if K[y][2]!='short': continue
                    u=chain(K,y,f) if K[y][0][-K[y][1]]<p else []   # lim(y)>=p: translated, nothing between
                    if not u: c0['short copied, stays']+=1; continue
                    d,j,_=K[y]; P,L=d[-j-1],d[-j]; m=a[0]
                    big=[z for z in range(y+1,lim) if K[z][2]!='short' and K[z][1]>=2 and y in K[z][0]]
                    sm=[z for z in range(y+1,lim) if y in K[z][0]]
                    k1=('short completes','n '+kd,'min n '+('<P' if m<P else '=P' if m==P else '=L' if m==L else '>L' if m>L else 'between'),'in medium/long' if big else 'in other rows' if sm else 'in no row'); c0[k1]+=1
                    if k1 not in ex or N<ex[k1][0]: ex[k1]=(N,sh(t)[-300:],'y',y,'z',(big or sm)[:1])
            m=1 if c!='limit' else 0 if rng.random()<w else rng.choice((1,1,2))
            q=tcall(t,m)[0]
            if len(q[0])>cap:
                if c=='limit': q=tcall(t,0)[0]
                else: break
            t=q
    for k,v in sorted(c0.items(),key=str): print(k,v,ex.get(k,''))
