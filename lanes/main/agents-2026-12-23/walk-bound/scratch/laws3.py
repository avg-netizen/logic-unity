from laws2 import *
def wr(P,i):
    r=P[i-1]; k=kind(r); return r[0][3] if k in 'NS' else None
def check3(X):
    out=[]; n=len(X); r=X[-1]; k=kind(r); s=r[0]
    kd=[None]+[kind(q) for q in X]; S=[None]+[sc(X,i) for i in range(1,n+1)]; Wr=[None]+[wr(X,i) for i in range(1,n+1)]
    if '?' in k: out.append('kind FAIL')
    if k in 'KFSV':
        for m in range(S[n]+1,n-(k=='V')):
            if S[m] and S[m]<S[n]: out.append(f'NC FAIL {k}{kd[m]}')
    if k in 'NS':
        q=Wr[n]
        out.append(f'wref {k} to {kd[q]}')
        for m in range(q+1,n):
            if S[m] and S[m]<q: out.append(f'W FAIL {k}{kd[m]}')
    if k=='K' and kd[s[1]]=='F':
        for m in range(s[1]+1,n):
            if S[m] and S[m]<=s[1] : out.append("C' FAIL")
            if Wr[m] and Wr[m]<=s[1]: out.append(f"C'' FAIL {kd[m]} {'eq b' if Wr[m]==s[1] else 'eq a' if Wr[m]==s[0] else 'lower'}")
    if k=='F':
        for m in range(s[2]+1,n):
            if Wr[m] and Wr[m]<s[2]: out.append(f"B'' {kd[m]} {'eq x BAD' if Wr[m]==s[0] else 'eq y' if Wr[m]==s[1] else 'lower' if Wr[m]<s[0] else 'mid BAD'}")
    if k=='N':
        a=Wr[n]
        if kd[a]=='V': out.append('N to V FAIL')
        if kd[a]=='F':
            for m in range(a+1,n):
                if Wr[m] and Wr[m]==X[a-1][0][0]: out.append('NF FAIL')
        if kd[a]=='K' and kd[S[a]]=='F':
            for m in range(a+1,n):
                if Wr[m] and Wr[m]<=S[a]: out.append('NKF FAIL'+(' eq b' if Wr[m]==S[a] else ''))
        for m in range(a+1,n):
            if Wr[m] and Wr[m]<a: out.append(f'N low wref: a {kd[a]} m {kd[m]}')
    return out
if __name__=='__main__':
    S=sample(40,40,12); S={P[:k] for P in S for k in range(5,len(P)+1)}|set(cone(13,60000))
    print(len(S))
    C=Counter(); ex={}
    for P in S:
        for w in check3(P):
            C[w]+=1
            if w not in ex or len(ex[w])>len(P): ex[w]=P
    for w,c in sorted(C.items()): print(c,w, ('   '+' '.join(kind(r)+str(list(r[0][:-2])) for r in ex[w])) if 'FAIL' in w or 'BAD' in w else '')
