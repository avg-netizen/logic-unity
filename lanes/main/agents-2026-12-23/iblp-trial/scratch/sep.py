"""sep.py seed seconds cap [ex]: D's two statements.  A_r = row r without its last entry r+1.
(Ex) medium or long tape row r: X-row phi(r) = phi(A_r) with the same step       (only with 4th argument ex; runs with a diagram)
(Sep) n control row (rule M), p(n)<=y1<lim(n), y1 medium or long, step>=2, y0>=p(n) a short row and a point of y1: min A_n < p(y0) or min A_n > lim(y0)"""
import time; from inv import *
def AA(t,r): return t[0][r-1][:-1],t[1][r-1]
def kind(a,l): return 'short' if len(a)<2*l else 'medium' if len(a)==2*l else 'long'
def sep(t):
    n=len(t[0]); a,l=AA(t,n); p=a[-l-1]; lim=a[-l]
    for y1 in range(max(p,1),lim):
        b,k=AA(t,y1)
        if k<2 or kind(b,k)=='short': continue
        for y0 in b[:-1]:
            if y0<p or y0<3: continue
            c,j=AA(t,y0)
            if kind(c,j)!='short': continue
            P,L=c[-j-1],c[-j]
            yield ('min<p(y0)' if a[0]<P else 'min>lim(y0)' if a[0]>L else 'OTHER %s'%('=p' if a[0]==P else '=lim' if a[0]==L else 'between')),y1,y0
if __name__=='__main__':
    seed,sec,cap=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]); X=len(sys.argv)>4; rng=random.Random(seed); t0=time.time(); c0=collections.Counter(); ex={}
    while time.time()-t0<sec:
        t=rng.choice((DD,DD,B.P_START,B.P_INIT)); w=rng.choice((.03,.1,.3)); P=Pair(t) if X else None
        for _ in range(6000):
            c=B.case(t)
            if c=='zero': break
            c0['calls']+=1
            if c=='M':
                for k,y1,y0 in sep(t):
                    c0['Sep',k]+=1
                    if k.startswith('OTHER') and (k not in ex or len(sh(t))<len(ex[k][0])): ex[k]=(sh(t),y1,y0)
            m=1 if c!='limit' else 0 if rng.random()<w else rng.choice((1,1,2))
            q=tcall(t,m)[0]
            if len(q[0])>cap:
                if c=='limit': m=0; q=tcall(t,0)[0]
                else: break
            if X:
                Q,why=answer(P,m,0)
                if Q is None: print('FAIL',why); break
                P=Q
                for r in range(4,len(q[0])+1):
                    a,l=AA(q,r); kk=kind(a,l)
                    if kk=='short' or l<2: continue
                    ok=P.X[P.phi(r)-1][:2]==(l,tuple(map(P.phi,a))); c0['Ex',kk,ok]+=1
                    if not ok and ('Ex' not in ex or len(sh(q))<len(ex['Ex'][0])): ex['Ex']=(sh(q),shX(P.X[3:]),r)
            t=q
    print('seed',seed); [print(k,v) for k,v in sorted(c0.items(),key=str)]; [print(k,str(v)[:900]) for k,v in ex.items()]
