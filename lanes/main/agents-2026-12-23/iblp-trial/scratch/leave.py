"""(Q) under a copy: row r (p<=r<=n) of T with last but one point q<p.  In X the way from phi(r) to phi(q) leaves the copied part at u (first point < phi(p)).
How often is u=phi(q)?  If u>phi(q): is there an entry of C_X, and does the way from u to phi(q) stay on entries of the control row?  leave.py seed seconds cap"""
import time; from inv import *
if __name__=='__main__':
    seed,sec,cap=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]); rng=random.Random(seed); t0=time.time(); c0=collections.Counter(); ex={}
    while time.time()-t0<sec:
        P=Pair(rng.choice((DD,DD,B.P_START,B.P_INIT))); w=rng.choice((.05,.2,.4))
        for _ in range(2000):
            c=B.case(P.t)
            if c=='zero': break
            m=1 if c!='limit' else 0 if rng.random()<w else rng.choice((1,1,2))
            if len(tcall(P.t,m)[0][0])>cap:
                if c=='limit': m=0
                else: break
            if c=='M':
                t=P.t; n=len(t[0]); C=t[0][-1]; l=t[1][-1]; p=C[-l-2]; cx=P.X[P.phi(n)-1]; fp=P.phi(p); src=cx[1][:len(cx[1])-cx[0]]
                for r in range(p,n+1):
                    row=t[0][r-1]; q=row[-3]
                    if q>=p: c0['q in copied part']+=1; continue
                    x=P.phi(r); 
                    while x>=fp: x=P.X[x-1][1][-2] if len(P.X[x-1][1])>1 else 0
                    if x==P.phi(q): c0['u = phi(q)']+=1; continue
                    way=[x]
                    while way[-1]>P.phi(q): way.append(P.X[way[-1]-1][1][-2])
                    k=('u > phi(q)','q<min' if q<C[0] else 'q>=min','way in C' if all(v in src for v in way) else 'way not in C')
                    c0[k]+=1; ex.setdefault(k,(sh(t),shX(P.X[3:]),'row',r,'q',q,'way',way,'src',src))
            Q,why=answer(P,m,0)
            if Q is None or check(Q): print('FAIL'); break
            P=Q
    print(dict(c0)); [print(k,str(v)[:900]) for k,v in ex.items()]
