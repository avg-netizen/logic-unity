"""gaps.py seed seconds cap.  Tapes only.  A gap of row n at place i: q(a_{i+1}) != a_i.
(1) where rows have gaps: kind, step, among the sources / at (p,lim) / among the targets.
(2) at every call by rule M: medium copied rows r0 (step>=2) whose copy is completed: is lim(r0)=min A_n, or are p(r0), lim(r0) both sources?"""
import time; from inv import *; from sep import AA,kind
if __name__=='__main__':
    seed,sec,cap=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]); only=sys.argv[4] if len(sys.argv)>4 else ''
    rng=random.Random(seed); t0=time.time(); c0=collections.Counter(); ex={}
    S=[('D',DD),('p_start',B.P_START),('p_init',B.P_INIT)]
    if only: S=[s for s in S if s[0]==only]
    while time.time()-t0<sec:
        nm,t=rng.choice(S); w=rng.choice((.03,.1,.3))
        for s in range(3000):
            c=B.case(t)
            if c=='zero': break
            N=len(t[0]); K={0:((0,),1,'')}
            for r in range(1,N+1): a,l=AA(t,r); K[r]=(a,l,kind(a,l))
            q=lambda v:K[v][0][-2] if v else -1
            if s%5==0:
              for r in range(4,N+1):
                a,l,kd=K[r]; k=len(a)-l
                for i in range(len(a)-1):
                    if q(a[i+1])!=a[i]:
                        pl='sources' if i+1<k else 'p,lim' if i+1==k else 'targets'
                        key=('gap',kd,'step1' if l==1 else 'step>=2',pl); c0[key]+=1
                        if key not in ex or r<ex[key][0]: ex[key]=(r,a,l,i,nm,sh((t[0][:r],t[1][:r])))
            if c=='M':
                a,l,kd=K[N]; k=len(a)-l; p=a[k-1]; lim=a[k]; F={a[i]:a[i+l] for i in range(k-1)}
                for r in range(p,lim):
                    b,e,kz=K[r]
                    if e<2 or kz!='medium': continue
                    P,L=b[-e-1],b[-e]
                    if L>=p or L<a[0]: c0['copied medium row, not touched']+=1; continue
                    if P<a[0]: key=('lim=min' if L==a[0] else 'lim>min>p',kd)
                    else: key=('both sources','gap' if q(F[L])!=F[P] else 'no gap',kd)
                    c0[key]+=1
                    if key not in ex or N<ex[key][0]: ex[key]=(N,'r0',r,b,e,nm,sh(t))
            m=1 if c!='limit' else 0 if rng.random()<w else rng.choice((1,1,2))
            u=tcall(t,m)[0]
            if len(u[0])>cap:
                if c=='limit': u=tcall(t,0)[0]
                else: break
            t=u
    for k,v in sorted(c0.items(),key=str): print(k,v,str(ex.get(k,''))[:330])
