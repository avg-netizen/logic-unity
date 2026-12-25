"""law.py seed seconds cap: rows z and short rows y0 that are points of z: which of p(y0), lim(y0) are points of z, and where is min A_z"""
import time; from inv import *; from sep import AA,kind
if __name__=='__main__':
    seed,sec,cap=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]); rng=random.Random(seed); t0=time.time(); c0=collections.Counter(); ex={}; nt=0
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
            nt+=1; N=len(t[0]); K={}
            for r in range(3,N+1): a,l=AA(t,r); K[r]=(a,l,kind(a,l))
            for z in range(4,N+1):
                b,k,kd=K[z]; S=set(b)
                for y0 in b[:-1]:
                    if y0<4 or K[y0][2]!='short': continue
                    c1,j,_=K[y0]; P,L=c1[-j-1],c1[-j]; m1=b[0]
                    rel='min<p' if m1<P else 'min=p' if m1==P else 'min=lim' if m1==L else 'min>lim' if m1>L else 'min between'
                    key=(kd if k>=2 else 'step 1 '+kd,rel,'p in' if P in S else 'p out','lim in' if L in S else 'lim out','inside %d'%len([v for v in b if P<v<L]),'L=q-way next' )
                    c0[key[:-1]]+=1
                    if key[:-1] not in ex or z<ex[key[:-1]][0]: ex[key[:-1]]=(z,b,k,'y0',y0,c1,j)
    print('tapes',nt)
    for k,v in sorted(c0.items(),key=str): print(k,v,ex[k])
