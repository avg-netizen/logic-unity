"""beam search for a tape below f(A) that represents A[n]; state = tape, kept by number of columns already found and by length"""
import sys,random,time; sys.path.insert(0,'.')
from rep import *
import rep
def embeds(T_,A,k):
    """first k columns occur, last row free"""
    s=shape(A)[:k]
    n=len(T_[0])
    for cut in range(n,3,-1):
        if represents((T_[0][:cut],T_[1][:cut]),A[:k],s): return cut
    return 0
def beam(A,n,sec,W=120,cap=90):
    C=expand(A,n); t0=time.time(); f=build(A)
    lay=[(f,len(A)-1)]; seen={f}
    while lay and time.time()-t0<sec:
        new=[]
        for t,k in lay:
            for m in ((0,1,2) if B.case(t)=='limit' else (0,)):
                p=call(t,m)
                if p is None or p in seen or len(p[0])>cap: continue
                seen.add(p); j=k
                while j<len(C) and embeds(p,C,j+1): j+=1
                while j>1 and not embeds(p,C,j): j-=1
                if j==len(C) and represents(p,C): return p,time.time()-t0
                new.append((p,j))
        random.shuffle(new); new.sort(key=lambda x:(-x[1],len(x[0][0])))
        lay=new[:W//2]+random.sample(new[W//2:],min(W//2,max(0,len(new)-W//2)))
    return None
if __name__=='__main__':
    a=lambda t:tuple(tuple(map(int,c)) for c in t.split())
    for t,n,sec in [x.split(':') for x in sys.argv[1:]]:
        A=a(t);n=int(n); r=beam(A,n,float(sec)); print(ms(A),n,'[n]=',ms(expand(A,n)),'found %d rows, %.0f s'%(len(r[0][0]),r[1]) if r else 'not found',flush=True)
        if r and len(r[0][0])<20: print('   ',sh(r[0]))
