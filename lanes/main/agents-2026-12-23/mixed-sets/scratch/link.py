"""link.py: two Mixed tapes of equal length and different value where the rows of the second follow from those of the first. Places only."""
from der import *
from star import comp,ecmp
T=lambda q:STEM+[(tuple(r),l) for r,l in star.rows(0,q)]
W=lambda w:('m','s','s',('s',),w)
ws=[(0,1,1),(0,1,2),(0,0,1),(0,0,2),(0,1,0,1),(0,1,0,2),(0,1,0,3)]
C={}
for w in ws:
    U=T(W(w));C[w]=(U,closure(U,2,60000));print(w,'rows',len(U),'last',U[-1],'pieces',len(C[w][1]))
print('first rows of the second kid in 0,0:',T(W((0,0)))[45:48])
for v in ws:
    for w in ws:
        U,S=C[v];V=C[w][0]
        if v!=w and len(U)==len(V):
            d=[k for k in range(len(U)) if U[k]!=V[k]]
            print('charts of',v,'are charts of',w,':',all(holds(S,*V[k]) for k in d),'| rows that differ',[k+1 for k in d],'| value order',ecmp(comp(W(v),0),comp(W(w),0)))
