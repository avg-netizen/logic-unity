# Tests of ordinal.py.
#   python3 ordtest.py random N 2 2    two conditions that give the upper bound, on N random pairs of terms per system, the
#                                      arguments being arbitrary ordinals: (i) arguments < value; (ii) p < q in the table and
#                                      the arguments of p < value of q  imply  value p < value q
#   python3 ordtest.py control N 2 2   the same with one level treated as if it had a record less, or as not poly: must fail
import sys, random
from ordinal import *
random.seed(1)
def pool(top):
    P=[nat(i) for i in range(6)]
    P+=[om(nat(1)),om(nat(2)),om(om(nat(1))),om(om(om(nat(1)))),ph(nat(1),Z),ph(nat(1),nat(1)),ph(nat(2),Z),ph(om(nat(1)),Z),
        ph(nat(1),Z,Z),ph(nat(1),Z,nat(1)),ph(nat(1),nat(1),Z),ph(nat(2),Z,Z),ph(nat(1),Z,Z,Z)]
    for _ in range(160):
        a,b,c=(random.choice(P) for _ in range(3)); r=random.random()
        if r<.3: x=add(a,b)
        elif r<.4: x=mul(a,b)
        elif r<.55: x=om(a)
        elif r<.7: x=add(a,nat(random.randrange(1,4)))
        elif r<.85: x=ph(a,b)
        else: x=ph(a,b,c)
        P.append(x)
    return sorted({x for x in P if cmpO(x,top)<0},key=functools.cmp_to_key(cmpO))
def test(s,ars,N):
    top=s.ordinal(); P=pool(top); bad=[]; used=0
    def term():
        c=random.randrange(len(ars)); k=ars[c]
        lo=random.random()<.5
        Q=P[:12+k] if lo else P
        return c,sorted(random.sample(range(len(Q)),min(k,len(Q))))
    def near(t):
        c,a=t; a=list(a)
        if random.random()<.5: c=random.randrange(len(ars))
        a=[max(0,min(len(P)-1,x+random.choice((0,0,0,1,-1,3,-3)))) for x in a]
        while len(a)<ars[c]: a.append(random.randrange(len(P)))
        a=sorted(set(a[:ars[c]]))
        return (c,a) if len(a)==ars[c] else None
    def val(t): return s.value(t[0],[P[i] for i in t[1]])
    for _ in range(N):
        p=term()
        if len(p[1])<ars[p[0]]: continue
        q=near(p) if random.random()<.6 else term()
        if q is None or len(q[1])<ars[q[0]] or p==q: continue
        kp,kq=keyof(s.d,*p),keyof(s.d,*q)
        if kq<kp: p,q=q,p
        vp,vq=val(p),val(q)
        if any(cmpO(P[i],vq)>=0 for i in q[1]) or any(cmpO(P[i],vp)>=0 for i in p[1]): bad.append(("i",p,q))
        if cmpO(vp,top)>=0: bad.append(("top",p))
        if all(cmpO(P[i],vq)<0 for i in p[1]):
            used+=1
            if cmpO(vp,vq)>=0: bad.append(("ii",p,q))
    return used,bad
class Low(Sys):
    """control: the poly flag is ignored"""
    def poly(self,cs,m): return False
class Low2(Sys):
    """control: a level with m records only raises the last place"""
    def after(self,st,m,poly):
        n=super().after(st,m,poly)
        return n if n[0]=="lin" or st[0]=="lin" else ("veb",st[1],st[2]+1)
if __name__=="__main__":
    mode,N,ars=sys.argv[1],int(sys.argv[2]),list(map(int,sys.argv[3:])); T=trees(ars); at=max(ars+[1])
    if mode=="random":
        u=b=0
        for d in T:
            s=Sys(d,ars,at); x,y=test(s,ars,N); u+=x; b+=bool(y)
            if y: print("BAD",d,show(s.ordinal()),y[0])
        print(ars,"systems",len(T),"pairs used",u,"systems with a failure",b)
    else:
        for C in (Low,Low2):
            ch=hit=0
            for d in T:
                s=C(d,ars,at)
                if s.ordinal()!=Sys(d,ars,at).ordinal(): ch+=1; hit+=bool(test(s,ars,N)[1])
            print(ars,C.__name__,"systems with a changed ordinal",ch,"failure found",hit)
