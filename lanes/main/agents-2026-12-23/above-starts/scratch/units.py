# units.py: tapes built of a root block and units [pair, d nodes]; what one call does with them
from path import S,parse,show,call,rule,stable,lab
def units(ds):
    P=list(S)
    for d in ds:
        k=len(P)+1; P.append(((2,3,k,k+1),1))
        for _ in range(d):
            n=len(P)+1; P.append(((0,1,2,k,n,n+1),3))
    return P
def common(P,Q):
    n=0
    while n<min(len(P),len(Q)) and P[n]==Q[n]: n+=1
    return n
if __name__=='__main__':
    for ds in ([0],[1],[2],[0,0],[1,0],[2,0],[1,1],[0,1,0],[1,0,0],[3,0],[0,2,0]):
        P=units(ds); Q=call(P)
        n=common(P,Q)
        print(ds,lab(P)[:2],show(P[3:])); print('     call: keeps',n,'then',show(Q[n:]), '' if stable(Q) else 'NOT stable')
        if 0 in ds and ds[-1]==0:
            X=Q
            for _ in range(2):
                if rule(X)!=5:
                    # last row a node: cut nodes till a pair is last
                    while X[-1][1]!=1: X=X[:-1]
                Y=call(X); n=common(X,Y); print('     again: cut to',len(X),'keeps',n,'then',show(Y[n:])[:260],'' if stable(Y) else 'NOT stable'); X=Y
