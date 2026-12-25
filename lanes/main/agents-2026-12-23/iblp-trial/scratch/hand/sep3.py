from sep import *
def scan3(t):
    pr=pairs(t); n0=len(t[0])
    rows=[None]+[(t[0][r-1][:-1],t[1][r-1]) for r in range(1,n0+1)]
    sh_={}
    for y in range(4,n0+1):
        if ty(t,y)=='S': A0,l0=rows[y]; k=len(A0)-l0; sh_[y]=(A0[k-1],A0[k])
    for n in range(4,n0+1):
        A,l=rows[n]; m=len(A); src=A[:m-l]; tg=A[l:]; a=src[-1]; c0=A[0]; lm=A[m-l]
        prn=[q for q in pr if q[0]<n]; own=[(n,y,)+sh_[y] for y in tg if y in sh_ and y<n]
        for y1,y0,p,L in prn:
            if y1>=max(a,1) and y0>=a and p<c0<=L: note('S7'+(' y1<lim' if y1<lm else ' y1>=lim'),t,(n,y1,y0,p,L,c0))
        frames=[('a',a,c0)]+[('g',P,mu) for i,P in enumerate(tg[:-1]) for mu in tg[:i+1]]
        for w,P,mu in frames:
            if P<4: continue
            for n1 in range(P,n):
                A1,l1=rows[n1]
                cs=[(c,'target') for c in A1[l1:] if c<mu]+([(A1[0],'min')] if A1[0]<mu else [])
                if not cs: continue
                reg='' if w=='g' else (' n1<lim' if n1<lm else ' n1>=lim')
                for own_,L_ in ((0,prn),(1,own)):
                    for y1,y0,p,L in L_:
                        if y1<n1: continue
                        for c,z in cs:
                            if p<c<=L: note(('S6 ' if own_ else 'S8 ' if w=='g' else 'S5 ')+w+' '+z+reg+(' mu=P' if mu==P else ' mu=first' if mu==tg[0] else ' mu mid') ,t,(n,n1,y1,y0,p,L,c,mu,P))
                            else: st['ok %d %s'%(own_,w)]+=1
if __name__=='__main__':
    rng=random.Random(int(sys.argv[1])); t0=time.time(); cap=int(sys.argv[3])
    while time.time()-t0<float(sys.argv[2]):
        t=rng.choice((DD,DD,B.P_START))
        for k in range(600):
            c=B.case(t)
            if c=='zero': break
            if rng.random()<.01: scan3(t)
            m=rng.choice((0,1,1,1,2)) if c=='limit' else 1
            u=call(t,m) if m else B.delete(t)
            if len(u[0])>cap:
                if c!='limit': break
                u=B.delete(t)
            t=u; st['calls']+=1
    for k in sorted(st,key=str): print(k,st[k])
    for k,(t,r) in ex.items(): print('--',k,r,len(t[0]),sh(t)[:700])
