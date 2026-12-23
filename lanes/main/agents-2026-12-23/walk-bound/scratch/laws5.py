from laws4 import *
def f(P,q):
    while q and kind(P[q-1])!='F': q=pp(P,q)
    return q and crit(P[q-1])
def check5(X):
    out=[]; n=len(X); r=X[-1]; k=kind(r); s=r[0]
    kd=[None]+[kind(q) for q in X]; S=[None]+[sc(X,i) for i in range(1,n+1)]; Wr=[None]+[wr(X,i) for i in range(1,n+1)]
    if k in 'NS':
        q=Wr[n]
        for m in range(q+1,n):
            if S[m] and S[m]<q:
                if not (kd[m]=='S' and Wr[m]>=q): out.append('W3 FAIL')
                rel='' if not S[q] else ('=' if S[m]==S[q] else '<' if S[m]<S[q] else '>')
                out.append(f'{k} ref {kd[q]} low S, its z {"=q" if Wr[m]==q else ">q"}, sc vs sc q {rel}')
    if k=='S':
        out.append(f"S z {kd[Wr[n]]} sc z vs t {S[Wr[n]] and ('=' if S[Wr[n]]==s[2] else '<' if S[Wr[n]]<s[2] else '>')} f(z)=t {f(X,Wr[n])==s[2]}")
    return out
if __name__=='__main__':
    S=sample(44,60,40); S={P[:k] for P in S for k in range(5,len(P)+1)}|set(cone(14,60000))
    print(len(S))
    C=Counter(); ex={}
    for P in S:
        for w in check5(P)+[w for w in check3(P) if 'FAIL' in w and 'W FAIL' not in w]:
            C[w]+=1
            if w not in ex or len(ex[w])>len(P): ex[w]=P
    for w,c in sorted(C.items()): print(c,w, ('   '+' '.join(kind(r)+str(list(r[0][:-2])) for r in ex[w])) )
