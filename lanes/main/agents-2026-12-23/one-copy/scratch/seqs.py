# seqs.py: for limit tapes P = U D + row with known rank: the ranks of U, U D, U D D, U D D D, U D^4
from table import *
import collections,sys
def parts(P):
    a=P[-1][0][3]; Q=tuple(P[:-1]); return Q[:a-1],Q[a-1:],a
def shift(D,a,d): return tuple((tuple(x if x<a else x+d for x in r),l) for r,l in D)
def power(P,k):
    U,D,a=parts(P)
    for j in range(k): U=U+shift(D,a,len(D)*j)
    return U
if __name__=='__main__':
    L=[tuple(rd(t)) for t,b in RT.items() if b is not None and t.count('/')<=8]
    L=[P for P in L if rule(list(P))==4 and P[:3]==tuple(S)]
    ask=[]
    for P in L:
        for k in range(5):
            r=norm(power(P,k),1500,120)
            if r and r[0]!='0' and r[0] not in RT and r[0].count('/')<=20: ask.append(r[0])
    ask=list(dict.fromkeys(ask)); print(len(L),'limit tapes;',len(ask),'new ranks to ask')
    open('ask.txt','w').write('\n'.join(ask)+'\n')
