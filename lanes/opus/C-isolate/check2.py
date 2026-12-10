"""Check a blocklp candidate: trim dead states (as OpusC.trimRC), isolate i, list violations.
Usage: check2.py file d i"""
import numpy as np, sys
fn=sys.argv[1]; dd=sys.argv[2]; ii=sys.argv[3]
sys.argv=['blocklp.py',dd,ii,'0','0']
exec(open('blocklp.py').read())
C=np.load(fn,allow_pickle=True).item()
M=build(C['F'],C['X'])
def supp(M): return sum((M[s]>1e-12).astype(int) for s in SY)>0
def closure(S,start,fwd):
    R={start}; ch=True
    while ch:
        ch=False
        for a in list(R):
            for b in range(n):
                e = S[a,b] if fwd else S[b,a]
                if e and b not in R: R.add(b); ch=True
    return R
print('min gap', gaps(M).min())
R=closure(supp(M),0,True); T={s:M[s].copy() for s in SY}
for s in SY:
    for a in range(n):
        if a not in R: T[s][a,:]=0
CR=closure(supp(T),Lst,False)
for s in SY:
    for b in range(n):
        if b not in CR: T[s][:,b]=0
print('reach',sorted(R),'coreach',sorted(CR),'trimmed min gap',gaps(T).min())
G=gaps(isolate(T,I)); bad=0
for k,(nm,_,_) in enumerate(RULES):
    for a in range(n):
        for b in range(n):
            if G[k,a,b] < -1e-7: bad+=1; print('  isolated violation',nm,(a,b),G[k,a,b])
print('violations',bad,'; (0,L) gaps trimmed:',np.round(gaps(T)[:,0,Lst],6))
if '-v' in sys.argv or bad:
    np.set_printoptions(precision=4,suppress=True)
    for s in SY: print(s); print(T[s])
