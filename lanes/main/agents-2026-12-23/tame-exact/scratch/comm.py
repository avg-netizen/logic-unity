# is M(P) = M(S), S = the tape P with all rows completed except the last one, which is only renamed?
from un import *
import random,sys,collections
def comp_but_last(p):
    q=p
    for k in reversed(range(len(p)-1)):
        if suitable(p[k][0]): q=fullcomp(q,k+1)
    return q
if __name__=='__main__':
    rng=random.Random(int(sys.argv[2]));c=collections.Counter();ex={}
    for N in range(4,9):
        for _ in range(int(sys.argv[1])):
            p=base+tuple(rng.choice(rows(i)) for i in range(3,N+1))
            S=comp_but_last(p);k=case(p)
            r=(N,k,case(S)==k,'same' if S==p else 'new')
            if k=='M': r+=(M(S)==M(p) if case(S)=='M' else None,)
            c[r]+=1
            if S!=p and (r[2]==False or r[-1]==False): ex.setdefault(r,(show(p),show(S),show(M(p)) if k=='M' else '',show(M(S)) if case(S)=='M' else case(S)))
    for r in sorted(c,key=str): print(r,c[r])
    for r in sorted(ex,key=str): print(r,*ex[r],sep='\n     ')
