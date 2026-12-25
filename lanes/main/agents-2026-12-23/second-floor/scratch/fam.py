from rules import *
from over import rows, rc
def D(k):
    P=list(S)
    for j in range(1,k+1): a=2*j; P+=[((a,a+1,a+2,a+3),1),((a,a+1,a+2,a+3,a+4),2)]
    return P
def lift(P,d,b=2):  # rows after the base, entries >=3 moved
    return [(tuple(x if x<=b else x+d for x in r),l) for r,l in P[2:]]
def add(U,P): return U+lift(P,len(U)-2)
P=D(1); A=S+[((2,3,4,5),1)]
def runp(X,k=12,w=300):
    for i in range(k):
        print(i,'rule',rule(X),'|',show(X)[len(show(S))+1:][:w]); 
        if rule(X)==1: return
        X=call(X)
if __name__=='__main__':
    for k in (1,2,3,4): print('D',k,stable(D(k)),show(D(k)))
    F={'P':P,'D2':D(2),'D3':D(3),'P+P':add(P,P),'P+P+P':add(add(P,P),P),'P(2,3,6,7)':P+[((2,3,6,7),1)],'P(2,3,6,7)(2,3,6,7,8)':P+[((2,3,6,7),1),((2,3,6,7,8),2)],
       'P(3,6,7)':P+[((3,6,7),1)],'P(4,6,7)':P+[((4,6,7),1)],'P(5,6,7)':P+[((5,6,7),1)],'P(2,6,7)':P+[((2,6,7),1)],'P(4,5,6,7)':P+[((4,5,6,7),1)],'P(3,4,5,6,7)':P+[((3,4,5,6,7),2)],'P(3,4,6,7)':P+[((3,4,6,7),1)],
       'A(0,1,2,3,5,6)':A+[((0,1,2,3,5,6),3)],'P(0,1,2,3,6,7)':P+[((0,1,2,3,6,7),3)],'P(0,1,2,4,6,7)':P+[((0,1,2,4,6,7),3)],'P(0,1,2,5,6,7)':P+[((0,1,2,5,6,7),3)],'P(2,3,4,5,6,7)':P+[((2,3,4,5,6,7),3)],
       'S(0,1,2,3,4,5)(2,3,4,5,6)..':None}
    F.pop('S(0,1,2,3,4,5)(2,3,4,5,6)..')
    names=list(F); print('not stable:',[n for n in names if not stable(F[n])])
    for a in names: print(f'{a:24}','reaches',[b for b in names if a!=b and isinstance(rc(F[a],F[b],3000),int)],'?',[b for b in names if a!=b and rc(F[a],F[b],3000) in('limit','err')])
    for n in ('D2','P(3,4,5,6,7)','P(2,3,4,5,6,7)'): print(n); runp(F[n],10)
