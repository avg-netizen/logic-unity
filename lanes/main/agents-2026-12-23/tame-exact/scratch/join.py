# chains below the children of unstable limit tapes (children whose chain needs no limit call): do the chains of child m and m+1 meet, where, and is the scan right
from rk import *
from cond2 import scan3
import sys,random,collections,time
def chain_of(p,b=1200,maxlen=100):
    out=[p]
    while case(out[-1])!='zero':
        if case(out[-1])=='limit' or len(out)>b or len(out[-1])>maxlen: return None
        out.append(step(out[-1],0))
    return out
def vals(ch):
    v={};r=0
    for p in reversed(ch):
        if case(p)=='successor': v[p]=r;r+=1   # rank of p.dropLast
    return v,r
def scanfails(L,c0,c1,m0,m1):
    v0,_=vals(c0);v1,_=vals(c1);i0={p:(m0,)+(0,)*i for i,p in enumerate(c0)};i1={p:(m1,)+(0,)*i for i,p in enumerate(c1)}
    bad=[]
    for p,x in v0.items():
        for q,y in v1.items():
            for (a,s,b,t) in ((i0[p],x,i1[q],y),(i1[q],y,i0[p],x)):
                w=scan3(L,L,a,b)
                if w!=(s<t): bad.append((a,s,b,t,w))
    return bad
if __name__=='__main__':
    n=int(sys.argv[1]);T=float(sys.argv[2]);rng=random.Random(int(sys.argv[3]));t0=time.time();c=collections.Counter();ex={}
    seen=set()
    while time.time()-t0<T:
        h=base+tuple(rng.choice(rows(i)) for i in range(3,n))
        if stable(h): continue
        L=h+(((0,1,2,rng.randint(3,n-1),n,n+1),3),)
        if L in seen: continue
        seen.add(L);clear();c['L']+=1
        C=[chain_of(step(L,m)) for m in range(3)]
        if None in C: c['hard']+=1;continue
        r=[vals(x)[1] for x in C]
        s1=set(C[1]);j=next(i for i,p in enumerate(C[0]) if p in s1)
        st=next(i for i,p in enumerate(C[0]) if stable(p))
        k=('const0' if not any(r) else 'const' if len(set(r))==1 else 'mono' if r==sorted(r) else 'NOTMONO')
        k+=' meet@child' if j==0 else ' meet<=stable' if j<=st else ' meet later'
        if any(r): k+=' scanbad' if scanfails(L,C[0],C[1],0,1) else ' scanok'
        c[k]+=1;ex.setdefault(k,[]).append((show(L),r,j,st))
    for k in sorted(c): print(k,c[k])
    for k in sorted(ex):
        for e in sorted(ex[k],key=lambda e:len(e[0]))[:3]: print('  ',k,e)
