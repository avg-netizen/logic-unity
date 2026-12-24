# need.py: how many rows of A_N does each value need?  (row a needs row x for each entry x < 2^N of row a)
import sys
def rows(N):
    S=2**N; R=[None]*(S+1)
    for a in range(S-1,0,-1):
        r=[a+1]
        while r[-1]!=S:
            x=r[-1]; q=R[x]; r.append(q[a%len(q)])
        R[a]=r
    return R
def ap(R,S,a,b): return b if a==S else R[a][(b-1)%len(R[a])]
def v(x): return (x&-x).bit_length()-1
for N,i,c,m,n in ((10,0,6,3,9),(11,0,5,3,10),(12,0,4,7,11),(13,0,3,3,12),(13,2,2,3,12),(17,2,1,2,16)):
    R=rows(N); S=2**N; u=[1]
    for k in range(3): u.append(ap(R,S,1,u[-1]))
    f=ap(R,S,u[i],c); val=ap(R,S,f,2**m)
    seen=set(); st=[f,u[i]]+([1,2] if i else [])
    while st:
        a=st.pop()
        if a in seen or a==S: continue
        seen.add(a); st+=R[a]
    print(N,(i,c,m),'f =',f,'f(2^m) =',val,'v2 =',v(val),'want',n,'rows needed',len(seen),'entries',sum(len(R[a]) for a in seen))
