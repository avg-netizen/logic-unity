from laws3 import *
def check4(X):
    out=[]; n=len(X); r=X[-1]; k=kind(r); s=r[0]
    kd=[None]+[kind(q) for q in X]; S=[None]+[sc(X,i) for i in range(1,n+1)]; Wr=[None]+[wr(X,i) for i in range(1,n+1)]
    # W corrected
    if k in 'NS':
        q=Wr[n]
        for m in range(q+1,n):
            if S[m] and S[m]<q and not(kd[m]=='S' and Wr[m]==q): out.append(f'W2 FAIL {k}{kd[m]}')
    # K-crit-F q; refs to p after q
    for ref,nm in ((S[n],'sc'),(Wr[n],'w')):
        if ref and kd[ref]=='F':
            for q in range(ref+1,n):
                if kd[q]=='K' and S[q]==ref: out.append(f'P: K at F p, later {k} {nm}-ref p')
    if k=='K':
        for m in range(s[1]+1,n):
            if Wr[m] and Wr[m]<s[1]: out.append(f"K n crit {kd[s[1]]}: {kd[m]} w-ref {'eq a' if Wr[m]==s[0] else 'below a FAIL' if Wr[m]<s[0] else 'mid FAIL'}")
    if k in 'FSVN':
        x,st,en=ctl(r) if k!='N' else (r[0][3],)*3
        for m in range(st,n):
            if Wr[m] and Wr[m]<x: out.append(f"{k} control: {kd[m]} low w-ref to {kd[Wr[m]]}"+(' crit F' if kd[Wr[m]]=='K' and kd[S[Wr[m]]]=='F' else ''))
    return out
if __name__=='__main__':
    S=sample(40,40,12); S={P[:k] for P in S for k in range(5,len(P)+1)}|set(cone(13,60000))
    print(len(S))
    C=Counter(); ex={}
    for P in S:
        for w in check4(P):
            C[w]+=1
            if w not in ex or len(ex[w])>len(P): ex[w]=P
    for w,c in sorted(C.items()): print(c,w, ('   '+' '.join(kind(r)+str(list(r[0][:-2])) for r in ex[w])) )
