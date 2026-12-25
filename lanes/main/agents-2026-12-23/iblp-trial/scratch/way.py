"""rows of T whose way (Q) in X has other points: are these in the block of q?  Which shape has the T-row?  Do they stay until a call copies them with q<p?  way.py seed seconds cap"""
import time; from inv import *
if __name__=='__main__':
    seed,sec,cap=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]); rng=random.Random(seed); t0=time.time(); c0=collections.Counter(); ex={}
    while time.time()-t0<sec:
        P=Pair(rng.choice((DD,DD,B.P_START,B.P_INIT))); w=rng.choice((.05,.2,.4))
        for _ in range(2000):
            c=B.case(P.t); t=P.t; n=len(t[0])
            if c=='zero': break
            C=t[0][-1]; l=t[1][-1]; p=C[-l-2] if c in('M','limit') else 10**9
            for r in range(4,n+1):
                q=t[0][r-1][-3]; x=P.phi(r); way=[]
                x=P.X[x-1][1][-2]
                while x>P.phi(q): way.append(x); x=P.X[x-1][1][-2]
                if not way: continue
                row=t[0][r-1]; L=len(row)-1; ll=t[1][r-1]
                k=('way',"in block of q" if way[0]<P.phi(q+1) else 'outside block',"whole block" if way[0]==P.phi(q+1)-1 and len(way)==P.phi(q+1)-1-P.phi(q) else 'part',
                   'r=q+1' if r==q+1 else 'r>q+1','len-2l=%d'%(L-2*ll))
                c0[k]+=1; ex.setdefault(k,(sh(t),'row',r,row,ll,'way',way,'phi(q)',P.phi(q)))
                c0['copied' if r>=p else 'fixed',c,('q<p' if q<p else 'q>=p')]+=1
            m=1 if c!='limit' else 0 if rng.random()<w else rng.choice((1,1,2))
            if len(tcall(P.t,m)[0][0])>cap:
                if c=='limit': m=0
                else: break
            Q,why=answer(P,m,0)
            if Q is None or check(Q): print('FAIL'); break
            P=Q
    for k,v in sorted(c0.items(),key=str): print(k,v)
    for k,v in ex.items(): print(k,str(v)[-330:])
