# the tape of rank ω: ranks of its first calls (rule 4), by tapes.py
from tapes import *
def expand(a,m,P):
    for _ in range(m):
        n=len(P); P=copy(P+(((a,n+1,n+2),1),))
        if P is None: return None
    return P
P=two+(((0,1,2,3,4),2),((0,1,2,3,4,5),3))
for m in range(1,7): Q=expand(P[-1][0][3],m,P[:-1]); print('omega tape, m =',m,run(Q,20000,20000)[:3])
A=run(two+(((0,1,2,3,4),2),((2,3,4,5),1)),100,1000); B=run(two+(((0,1,2,3,4),2),((0,1,2,3,4,5),2)),100,1000)
print('the two tapes of rank ω^ω reach the same tape under rule 4, without a step of rule 3:',A[3]==B[3],A[1]==B[1]==0)
Q=A[3]
for m in range(1,4):
    R=expand(Q[-1][0][3],m,Q[:-1]); print('its call m =',m,'leads to',run(R,5000,3000))
