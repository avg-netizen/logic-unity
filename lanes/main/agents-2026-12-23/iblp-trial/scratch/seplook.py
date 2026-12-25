"""how the triples (n,y1,y0) of (Sep) look, for EVERY row n of a tape (not only the last): p(n)<=y0<y1<lim(n)"""
import time; from inv import *; from sep import AA,kind
def look(t):
    N=len(t[0]); K={}
    for r in range(3,N+1): a,l=AA(t,r); K[r]=(a,l,kind(a,l))
    for y1 in range(4,N+1):
        b,k,kd=K[y1]
        if k<2 or kd=='short': continue
        for i,y0 in enumerate(b[:-1]):
            if y0<4 or K[y0][2]!='short': continue
            c,j,_=K[y0]; pl='q' if i==len(b)-2 else 'p' if i==len(b)-k-1 else 'source' if i<len(b)-k-1 else 'target'
            m1,P,L=b[0],c[-j-1],c[-j]
            rel=lambda m:'<p' if m<P else '=p' if m==P else '=lim' if m==L else '>lim' if m>L else 'betw'
            yield ('pair',kd,pl,'min y1 '+rel(m1)),y1,y0
            for n in range(y1+1,N+1):
                a,l,_=K[n]
                if len(a)-l-1>=0 and a[-l-1]<=y0 and y1<a[-l]: yield ('triple',kd,pl,'kind n '+_,'min y1 '+rel(m1),'min n '+rel(a[0])),y1,y0,n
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
            if s%5: continue
            for k,*r in look(t):
                c0[k]+=1
                if k not in ex or len(t[0][:max(r)])<len(ex[k][0][0]): ex[k]=((t[0][:max(r)],t[1][:max(r)]),r)
    for k,v in sorted(c0.items(),key=str): print(k,v,ex[k][1],sh(ex[k][0])[:420])
