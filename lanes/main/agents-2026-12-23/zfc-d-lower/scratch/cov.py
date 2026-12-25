import sys,os
A='/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-23'
sys.path.insert(0,A+'/matrix-tapes/scratch'); os.chdir(A+'/matrix-tapes/scratch')
from iblp import *
def op(X,n):
    if n==0 or piv(X[-1])==0: return X[:-1]
    return expandX(X,1)[:len(X)] if n==1 else expandX(X,n-1)
S=((1,(0,1),()),(1,(0,1,2),()),(2,(0,1,2,3),()))
four=S+((1,(2,3,4),()),); P=four+((2,(2,3,4,5),()),); D=P+((1,(4,5,6),()),)
assert D==rd(DD)
for n,X in (('four',four),('P',P),('D',D)):
    print(n,shX(X))
    for k in range(4): print('  [%d]'%k,shX(op(X,k)))
