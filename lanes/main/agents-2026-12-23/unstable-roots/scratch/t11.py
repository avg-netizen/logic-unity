from ord import *
# exhaustive: six-row tapes whose completed form has a smaller rank
c=0;k=0
import time;t0=time.time()
def val(x,b=1500):
    try:return rk(x,b)
    except(Hard,RecursionError):return None
LIM[0]=80
for h in tapes(6):
    if h[-1][0][:3]==(0,1,2) and len(h[-1][0]) in(5,6) or stable(h): continue
    k+=1
    a=val(h)
    if not a: continue
    b=val(comp(h))
    if b is not None and b<a: c+=1; print('LOWER',show(h),so(a),'|',show(comp(h)),so(b),flush=True)
    if len(mem)>300000: mem.clear();step.cache_clear()
print('six rows, unstable',k,'lower',c,time.time()-t0)
