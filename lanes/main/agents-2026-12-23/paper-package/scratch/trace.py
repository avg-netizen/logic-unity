# One run of the parser on print(M([s];[0,1])), with the choices it makes; for the page before section 5.
import sys
sys.path.insert(0,sys.argv[1]); from defs import *
p=M(S,S,[S],[0,1]); U=prt(p); P=U[3:]
f=lambda r:'(%s;%d)'%(','.join(map(str,r[0])),r[1])
for i,r in enumerate(U,1): print(i,f(r)); assert r[0][-2:]==(i,i+1) or i<4
print('canon(p)==p',canon(p)==p,'|U|',len(U),'D(%d,0,P)'%(len(P)-20))
for i in range(len(P)):
    P1=P[:i]; j=slot(P1); j1=j+len(T(0,j)); b=Bl(P1,j,j1); H=P1+T(0,j)+b
    if P[:len(H)]==H:
        de=mon(j1,4)+len(b); Z=P[len(H):]; print('i',i,'j',j,"j'",j1,'|Bl|',len(b),'|H|',len(H),'delta',de,'|Z|',len(Z),'D(P1)',D(22,0,P1))
        for n in range(len(Z)+1):
            Y=Z[:n]; Y1=unr(de,Y)
            if rel(mon(j1,3),de,Y1)==Y: print('  n',n,'renaming fits; D:',D(22,0,Y1),'stream:',stream(22,0,S,S,Z[n:]) if D(22,0,Y1) else None)
o=slot(F+L(0,F,F,9)); l=L(0,F,F,o); print('o',o,'lambda',len(l),'kid delta',mon(o,4)+len(l),'link row',f(node(o,o+21)))
print('parse',parse(U)); print('len T_k',[len(T(k,5)) for k in range(5)])
for k in range(4):
    for j in range(4,40): assert len(T(k,j))==2+6*k
# general shape: rows of a move, counted
for q in [M(S,S,[],[]),M(M(S,S,[],[]),S,[R(S)],[0,1,0]),M(S,M(S,S,[S],[0]),[S,S],[1,0])]:
    for k in range(3):
        a,b=len(RR(k,q[1])),len(RR(k,q[2])); d=len(q[3]); la=2+6*k+4+a+b
        assert len(RR(k,q))==a+la+sum(la+len(RR(k,q[3][x])) if x<d else 1 for x in q[4])
        V=RR(k,q)
        for i,r in enumerate(V,4): assert r[0][-2:]==(i,i+1)
