"""tapes only: types of the rows at the points of a row"""
import sys,time
sys.path.insert(0,'/home/other/storage/projects/palace2/projects/logic-unity/lanes/main/agents-2026-12-23/matrix-tapes/scratch')
from iblp import *
import random,collections
st=collections.Counter(); ex={}
def ty(t,r):
    if r<1: return '0'
    m=len(t[0][r-1])-1; return 'SML'[m-2*t[1][r-1]+1]
def scan(t):
    n=len(t[0])
    for r in range(4,n+1):
        A=t[0][r-1][:-1]; l=t[1][r-1]; m=len(A); T_=ty(t,r)
        L1='1' if l==1 else ''
        w=''.join(ty(t,x) for x in A)
        low,hi=w[:m-l],w[m-l:]
        # word: the source part, then lim, then the rest without r itself
        st[(T_+L1,'lim',hi[0])]+=1
        st[(T_+L1,'p',low[-1])]+=1
        if T_!='S' and 'S' in hi[1:-1]: st[(T_+L1,'high has S')]+=1
        elif T_!='S': st[(T_+L1,'high no S')]+=1
        if T_=='S': st[('S','high %s'%('has S' if 'S' in hi[1:-1] else 'no S'))]+=1
        if T_=='M' and l>1 and 'S' in (hi[0],): 
            if 'limS' not in ex or len(ex['limS'][0][0])>n: ex['limS']=(t,r)
if __name__=='__main__':
    rng=random.Random(int(sys.argv[1])); t0=time.time(); cap=int(sys.argv[3])
    while time.time()-t0<float(sys.argv[2]):
        t=rng.choice((DD,DD,B.P_START))
        for k in range(400):
            c=B.case(t)
            if c=='zero': break
            m=rng.choice((0,1,1,1,2)) if c=='limit' else 1
            u=call(t,m) if m else B.delete(t)
            if len(u[0])>cap:
                if c!='limit': break
                u=B.delete(t)
            t=u; st['calls']+=1
            if rng.random()<.2 or c=='M': scan(t)
    for k in sorted(st,key=str): print(k,st[k])
    for k,(t,r) in ex.items(): print(k,r,sh(t)[:1200])
