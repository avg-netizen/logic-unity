# embed.py: the entries of the limit tape L above F, and their runs. (An earlier program under this name tested the nested copy of a tape; ClaudeRank2Linked.le_lam proves it.)
from frame import *
F=S+parse('2,3,4,5/1 0,1,2,4,5,6/3')
E1=F+parse('0,1,2,3,4,5,6,7/4 0,1,2,3,4,5,7,8/4')
X=E1
for k in range(14):
    print(k,len(X),{1:'base',2:'drop',3:'succ',4:'LIMIT',5:'copy'}[rule(X)],show(X[5:])[:330])
    if rule(X) in (1,4): break
    X=call(X)
