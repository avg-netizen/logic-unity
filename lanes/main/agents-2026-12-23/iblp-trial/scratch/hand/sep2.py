from sep import *
import sep
def scan2(t):
    pr=pairs(t); n0=len(t[0])
    rows=[None]+[(t[0][r-1][:-1],t[1][r-1]) for r in range(1,n0+1)]
    for n in range(4,n0+1):
        A,l=rows[n]; m=len(A); src=A[:m-l]; tg=set(A[l:]); a=src[-1]; c0=A[0]; lm=A[m-l]; T=ty(t,n)+('1' if l==1 else '')
        # S3: self
        for y0 in A[:-1]:
            if y0<4 or ty(t,y0)!='S': continue
            A0,l0=rows[y0]; k=len(A0)-l0; p,L=A0[k-1],A0[k]
            hk=y0 in tg
            for c in tg:
                if p<c<=L: note('S3 row %s, y0 %s'%(T,'target' if hk else 'no target'),t,(n,y0,p,L,c))
        if a<4: continue
        for n1 in range(a,lm):
            A1,l1=rows[n1]; m1=len(A1); 
            cs=[(c,'target') for c in A1[l1:] if c<c0]+([(A1[0],'min')] if A1[0]<c0 else [])
            if not cs: continue
            for y1,y0,p,L in pr:
                if not n1<=y1<n: continue
                for c,w in cs:
                    if p<c<=L: note('S5 %s, y0 %s, y1 %s lim(n)'%(w,'>=a' if y0>=a else '<a','<' if y1<lm else '>='),t,(n,n1,y1,y0,p,L,c))
                    else: st['S5 ok']+=1
if __name__=='__main__':
    rng=random.Random(int(sys.argv[1])); t0=time.time(); cap=int(sys.argv[3])
    while time.time()-t0<float(sys.argv[2]):
        t=rng.choice((DD,DD,B.P_START))
        for k in range(600):
            c=B.case(t)
            if c=='zero': break
            if rng.random()<.02: scan2(t)
            m=rng.choice((0,1,1,1,2)) if c=='limit' else 1
            u=call(t,m) if m else B.delete(t)
            if len(u[0])>cap:
                if c!='limit': break
                u=B.delete(t)
            t=u; st['calls']+=1
    for k in sorted(st,key=str): print(k,st[k])
    for k,(t,r) in ex.items(): print('--',k,r,len(t[0]),sh(t)[:700])
