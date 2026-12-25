from seqs import *
B=[tuple(S)]
for i in (4,5,6,7): B=[P+(r,) for P in B for r in voc(i,True)]
A=[P for P in B if P[-1][0][:3]!=(9,)]
Q=[P+(lim(p,8),) for P in A for p in range(3,8)]
Q+=[tuple(rd(l))+(lim(p,8),) for l in load('Dump.7.log') for p in range(4,8)]
Q=[P for P in dict.fromkeys(Q) if rule(list(P))==4]
open('uni8.txt','w').write('\n'.join(map(wr,Q))+'\n'); print(len(Q))
