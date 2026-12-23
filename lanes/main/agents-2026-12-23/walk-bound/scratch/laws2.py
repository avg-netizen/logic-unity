from laws import *
def sc(P,n):
    r=P[n-1]; k=kind(r); s=r[0]
    return {'K':s[1],'F':s[2],'S':s[2],'V':s[3]}.get(k) if len(s)>3 else None
def ctl(r):
    s,l=r; return s[0],fe(s,l+2),fe(s,l+1)   # x (smallest moved), start, end of block
def check(X):
    out=[]; n=len(X); r=X[-1]; k=kind(r)
    if k not in 'KFSV': return out
    scs=[None]+[sc(X,i) for i in range(1,n+1)]
    kd=[None]+[kind(q) for q in X]
    # k1..k4
    s=r[0]
    if k=='K':
        if pp(X,s[1])!=s[0] or kd[s[1]] not in 'NFS': out.append('k1 FAIL')
    else:
        if k in'FS' and not(kd[s[2]]=='K' and pp(X,s[2])==s[1] and kd[s[1]] in 'NS' and pp(X,s[1])==s[0]): out.append('k23 FAIL')
        if k=='V' and not(X[n-2]==(s[:4]+(n-1,n),3) and kd[s[3]]=='F' and pp(X,s[3])==s[2] and s[3]==n-2): out.append('k4 FAIL')
    # A*
    for m in range(1,n+1):
        if kd[m]=='K':
            b=scs[m]
            for m0 in range(b+1,n+1):
                if scs[m0]==pp(X,b) and n in(m,m0): out.append(f'A* FAIL {kd[m]} {kd[m0]} order {m<m0}')
            if kd[b]=='F' and any(kd[q]=='V' and scs[q]==b and n in(m,q) for q in range(b+1,n+1)): out.append('C FAIL')
    x,st,en=ctl(r)
    if k in 'FS' :
        t=scs[n]
        for m in range(t+1,n):
            if scs[m]==x: out.append(f'B FAIL {k}')
    for m in range(st,en):
        if scs[m] and scs[m]<x:
            out.append(f'low: control {k} (x {kd[x]}), row {kd[m]} first={m==st} sc {kd[scs[m]]} ; x {"desc" if desc(X,x,scs[m]) else "NOT desc"} of sc')
            for b in range(m,n):
                if pp(X,b)==scs[m] and any(kd[q]=='K' and scs[q]==b for q in range(b,n)): out.append('D FAIL '+k+kd[m]+kd[b])
    return out
def desc(X,x,a):
    while x>a: x=pp(X,x)
    return x==a
if __name__=='__main__':
    S=sample(40,40,12); S={P[:k] for P in S for k in range(5,len(P)+1)}|set(cone(13,60000))
    print(len(S))
    C=Counter(); ex={}
    for P in S:
        for w in check(P):
            C[w]+=1
            if w not in ex or len(ex[w])>len(P): ex[w]=P
    for w,c in sorted(C.items()): print(c,w, ('   '+str(ex[w])) if 'FAIL' in w else '')
