"""where named tapes lie relative to D (cmp of tp.py: order of the row lists inside one stable cone), and walks down from D towards them"""
from inv import *
names={'p_start':B.P_START,'p_init':B.P_INIT,'fig17':B.P_FIG17,'p_BO':B.P_BO,'C8':C8,'p_omega':B.P_OMEGA,'p_prime':B.P_PRIME,'eps0 figure':B.P_EPS0_FIG,'p_EP':B.P_EP,'P (4,5,6,7)(4,5,6,7,8)':None}
for n,x in names.items():
    if x: print(n,sh(x),'cmp with D:',cmp(x,DD))
def reach(p,q,lim=20000):
    """follow p down by the largest call not below q"""
    k=0
    while p!=q and k<lim:
        c=B.case(p)
        if c=='zero': return False,k
        best=None
        for m in ((0,1,2,3) if c=='limit' else (1,)):
            r=call(p,m)
            # least call whose cone still contains q: q <= r
            v=cmp(q,r)
            if v is not None and v<=0: best=r;break
        if best is None: return None,k
        p=best;k+=1
        if len(p[0])>200: return 'long',k
    return p==q,k
for n,x in names.items():
    if x: print('D ->',n,reach(DD,x),'   ',n,'-> D',reach(x,DD))
