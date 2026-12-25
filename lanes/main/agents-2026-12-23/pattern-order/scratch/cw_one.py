# cw_one.py: one pattern, one component: is (0,0)(1,0)(2,1)(2,0)(1,1) covered at phi(1,w+1) = epsilon_(w+1)?  The chains needed are listed by hand and closed under initial chains; pred of cw.py reads off the relations.
import cw
E=lambda b: cw.phi(cw.ONE,b); w=cw.W; one=cw.ONE; F=E(cw.add(w,one)); G=E(w)
a=((F,w),); b=((F,w),(G,w)); c=((F,w),(G,w),(G,)); d=((F,w),(G,w),(cw.add(G,one),)); e=((F,w),(F,))
L=[((F,),),a,((F,w),(G,)),b,c,d,e]
# the chains are regular: indices below rho, nu-indices at most mu
assert cw.cm(w,cw.mu(F[0]))<=0 and cw.cm(w,cw.mu(G[0]))<=0
for x in (((F,w),(G,)),c,d,e): assert cw.cm(x[-1][0],cw.rho(x[:-1]))<0
assert all(cw.less(L[i],L[i+1]) for i in range(len(L)-1))
ix={x:i for i,x in enumerate(L)}; by={}
for x in L:
    h=x if len(x[-1])==1 else x[:-1]+((x[-1][0],),); by.setdefault(h,[]).append((cw.Z if len(x[-1])==1 else x[-1][1],ix[x]))
R=[cw.pred(x,ix,by) for x in L]; pts=[ix[x] for x in (a,b,c,d,e)]
P=[p for p in cw.patterns(5) if cw.mat(p)=='(0,0)(1,0)(2,1)(2,0)(1,1)'][0]
print('covered:',all(pts[i] in R[pts[j]][0] for i,j in P[1]) and all(pts[i] in R[pts[j]][1] for i,j in P[2]),' points:',[cw.cname(L[i]) for i in pts])
lo=((E(cw.phi(cw.Z,cw.num(2))),w),(cw.add(E(cw.phi(cw.Z,cw.num(2))),cw.num(2)),)); print('below the value of (0,0)(1,1)(1,0)(1,0):',cw.less(e,lo))
up=((E(w),w),(cw.add(E(w),one),)); print('above the value of (0,0)(1,1)(1,0):',cw.less(up,e))
