"""one row: the image of A[2^m - 1] is call m of the image of A, literally"""
from rep import *
two=lambda A:tuple((c[0],0) for c in A)
n=bad=0
for L in range(1,8):
    for A in standard(1,L):
        if len(A)!=L: continue
        f=build(two(A)); par=parents(A)[0][-1]
        for m in (0,1,2):
            C=expand(A,2**m-1) if par>=0 else A[:-1]
            if par<0 and m: continue
            if not C: continue
            n+=1; g=build(two(C)); h=B.E(f,m)
            if g!=h: bad+=1; print(ms(A),m) if bad<4 else None
print('one row, up to 7 columns: calls compared',n,'different',bad)
# where copies hang: every valid last row with entries below 9
import itertools
c=[0,0]
for i in range(3,10):
    for k in range(1,i):
        for q in itertools.combinations(range(i),k):
            s=q+(i,i+1); N=len(s)
            for l in ([N//2] if N%2 else ([1] if N==4 else [N//2-1,N//2])):
                if N<l+2 or s[-l-2]<1: continue
                x=s.index(s[-l-2]); lim=s[-l-1]
                im=[s[j+l] for j in range(x)]
                c[0]+=1; c[1]+=any(s[x]<v<lim for v in im)
print('last rows',c[0],'with an image strictly inside the copied interval',c[1])
