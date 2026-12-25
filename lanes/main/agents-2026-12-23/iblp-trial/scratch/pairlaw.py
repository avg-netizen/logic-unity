"""pairlaw.py seed seconds cap: pairs (x,y) of a row n (all kinds), y a short row.  If p(y) or lim(y) is the partner of a source a of n: is x short with p(x)=a, lim(x)=a?"""
import time; from inv import *; from sep import AA,kind
if __name__=='__main__':
    seed,sec,cap=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]); rng=random.Random(seed); t0=time.time(); c0=collections.Counter(); ex={}
    while time.time()-t0<sec:
        t=rng.choice((DD,DD,B.P_START,B.P_INIT)); w=rng.choice((.03,.1,.3))
        for s in range(3000):
            c=B.case(t)
            if c=='zero': break
            m=1 if c!='limit' else 0 if rng.random()<w else rng.choice((1,1,2))
            q=tcall(t,m)[0]
            if len(q[0])>cap:
                if c=='limit': q=tcall(t,0)[0]
                else: break
            t=q
            if s%4: continue
            N=len(t[0]); K={}
            for r in range(1,N+1): a,l=AA(t,r); K[r]=(a,l,kind(a,l))
            for n in range(4,N+1):
                a,l,kd=K[n]; k=len(a)-l
                back={a[i+l]:a[i] for i in range(k)}
                for i in range(k-1):            # y<n
                    x,y=a[i],a[i+l]
                    if y<4 or K[y][2]!='short': continue
                    c1,j,_=K[y]; P,L=c1[-j-1],c1[-j]
                    if x<1: X=('x=0',)*3
                    else:
                        d,e,xk=K[x]; X=(xk+('' if e>1 else '1'),d[-e-1] if len(d)>e else None,d[-e] if len(d)>=e else None)
                    r=lambda v,w:'not a target' if v not in back else 'ok' if back[v]==w else 'BAD'
                    key=(kd,'x '+X[0],'p '+r(P,X[1]),'lim '+r(L,X[2])); c0[key]+=1
                    if key not in ex or n<ex[key][0]: ex[key]=(n,a,l,'x',x,K.get(x),'y',y,c1,j)
    for k,v in sorted(c0.items(),key=str): print(k,v,ex[k])
