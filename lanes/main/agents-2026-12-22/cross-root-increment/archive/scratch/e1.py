# Exploration for G = eps over the seed base: single steps only, no search.
from tapes import *
T=epsStep; fR=factorRows
P0=stem+fR+movePosition(T)(slot(fR))   # stem ++ pb epsStep 0
print(len(P0), case(P0)); show(P0,8)
# prefixes of P0 after fR ++ epsStep 9, and their case / first child
for L in range(len(stem+fR)+2, len(P0)+1):
    Q=P0[:L]
    c=case(Q)
    ch=rawStep(Q,0)
    print('prefix len',L,'last',Q[-1],'case',c,'child len',None if ch is None else len(ch))
    if ch is not None:
        show(ch,8)
