"""laws on tapes alone: tables (g), (Sep) (sep), S3 and S5 (sep2), frames (sep3); g is the common part"""
from g import *
st=collections.Counter(); ex={}
def note(k,t,o):
    st[k]+=1
    if k not in ex or len(t[0])<len(ex[k][0][0]): ex[k]=(t,o)
def pairs(t):
    """(y1,y0,p,lim): short y0 (l>=3) point of an M/L row y1, l>=2"""
    out=[]
    for y1 in range(4,len(t[0])+1):
        if ty(t,y1)=='S' or t[1][y1-1]==1: continue
        for y0 in t[0][y1-1][:-2]:
            if y0<4 or ty(t,y0)!='S': continue
            A0=t[0][y0-1][:-1]; l0=t[1][y0-1]; k=len(A0)-l0
            out.append((y1,y0,A0[k-1],A0[k]))
    return out
def scan(t):
    pr=pairs(t); n0=len(t[0])
    for n in range(4,n0+1):
        A=t[0][n-1][:-1]; l=t[1][n-1]; m=len(A)
        src=A[:m-l]; a=src[-1]
        for y1,y0,p,L in pr:
            if y1>=n: continue
            for j,P in enumerate(src):
                # target pairs
                gP=A[j+l]
                if y0>=gP:
                    for i in range(j+1):
                        c=A[i+l]
                        if p<c<=L: note('target c=g(t%s), P=g(%s)'%('1' if i==0 else '>1','p' if j==len(src)-1 else 't'),t,(n,y1,y0,p,L,c,gP))
                        else: st['ok']+=1
            if y0>=a and y1<A[m-l]:
                for i,c in enumerate(src):
                    if p<c<=L: note('source c=t%s'%('1' if i==0 else '>1'),t,(n,y1,y0,p,L,c))
if __name__=='__main__':
    rng=random.Random(int(sys.argv[1])); t0=time.time(); cap=int(sys.argv[3])
    while time.time()-t0<float(sys.argv[2]):
        t=rng.choice((DD,DD,B.P_START))
        for k in range(600):
            c=B.case(t)
            if c=='zero': break
            if rng.random()<.03: scan(t)
            m=rng.choice((0,1,1,1,2)) if c=='limit' else 1
            u=call(t,m) if m else B.delete(t)
            if len(u[0])>cap:
                if c!='limit': break
                u=B.delete(t)
            t=u; st['calls']+=1
    for k in sorted(st,key=str): print(k,st[k])
    for k,(t,r) in ex.items(): print('--',k,r,len(t[0]),sh(t)[:700])
