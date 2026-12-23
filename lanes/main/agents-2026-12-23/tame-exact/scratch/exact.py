# the exact condition at an unstable limit tape, against brute force (linear cones): for m<n, V = the first tape with |E_m| rows below E_n
from join import *
def fails(P,Q,cp,cq):
    v0,_=vals(cp);v1,_=vals(cq);i0={p:(0,)*i for i,p in enumerate(cp)};i1={p:(0,)*i for i,p in enumerate(cq)}
    for p,x in v0.items():
        for q,y in v1.items():
            if scan3(P,Q,i0[p],i1[q])!=(x<y) or scan3(Q,P,i1[q],i0[p])!=(y<x): return True
    return False
if __name__=='__main__':
    n=int(sys.argv[1]);T=float(sys.argv[2]);rng=random.Random(int(sys.argv[3]));t0=time.time();c=collections.Counter();ex={}
    while time.time()-t0<T:
        h=base+tuple(rng.choice(rows(i)) for i in range(3,n))
        if stable(h): continue
        L=h+(((0,1,2,rng.randint(3,n-1),n,n+1),3),);clear()
        C=[chain_of(step(L,m),500,50) for m in range(3)]
        if None in C: continue
        for m,k in ((0,1),(1,2),(0,2)):
            E,F=C[m],C[k];l=len(E[0]);V=next(p for p in F if len(p)==l);iv=F.index(V)
            rE,rF,rV=vals(E)[1],vals(F)[1],vals(F[iv:])[1]
            pred=(rE<=rV or rF<=rV) and not fails(E[0],V,E,F[iv:])
            real=not bool(fails(E[0],F[0],E,F))
            kind=('V=E' if V==E[0] else 'V=comp' if V==comp(E[0])[:l] else 'other')
            z=(kind,'fit' if real else 'unfit',pred==real, 'rE%srV'%('<' if rE<rV else '=' if rE==rV else '>'),'const' if rF==rE else 'grow' if rF>rE else 'FALL', 'rV=0' if rV==0 else '')
            c[z]+=1;ex.setdefault(z,(show(L),m,k,rE,rF,rV))
    for z in sorted(c): print(z,c[z],ex[z] if 'grow' in z or z[2]!=True else '')
