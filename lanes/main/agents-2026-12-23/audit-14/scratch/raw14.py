# The same numbers from the raw steps: all tapes of the chain cones with at most K rows, in decreasing order, and among them
# those that a row can follow; below the tape of eps_0 (the largest such tape with 6 rows below eps_1 is found by the walk).
import sys; sys.path.insert(0,'../../row-count/scratch'); sys.dont_write_bytecode=True
from walk import *
K=int(sys.argv[1]); W=walk(K+1); S=set(W); assert len(S)==len(W)
early={P[:-1] for P in S if len(P)>2}
order=[P for P in W if P in early]           # decreasing
six=[P for P in order if len(P)==6]
print('tapes',[sum(len(P)==k for P in W) for k in range(2,K+1)]); print('names',[sum(len(P)==k for P in order) for k in range(2,K+1)])
for t in six[:2]:
    i=order.index(t); lo=order[i+1:]; print(t[2:],[sum(len(P)==k for P in lo) for k in range(2,K+1)])
