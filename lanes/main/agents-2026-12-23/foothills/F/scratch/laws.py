# NOTE 5: for every law u = v (words, first applied letter first) with positive weights p, q, gcd 1, first letters and last letters
# different: the polynomial C of the law, its degree against N-p-q+1, its end coefficients; and an exact check of solutions.
import itertools, math
from fractions import Fraction
def poly(w,p,q,l):
    P={};j=0
    for c in w:
        if c==l: P[j]=P.get(j,0)+1
        j+= p if c=='f' else q
    return P,j
def divide(A,B):              # exact division of coefficient lists
    A=A[:];Q=[0]*(max(len(A)-len(B)+1,0))
    for i in range(len(Q)-1,-1,-1):
        Q[i]=Fraction(A[i+len(B)-1],B[-1])
        for k,b in enumerate(B): A[i+k]-=Q[i]*b
    assert not any(A); return Q
seen={};bad=0;count=0
for lu in range(1,7):
    for lv in range(lu,8):
        for u in itertools.product('fg',repeat=lu):
            for v in itertools.product('fg',repeat=lv):
                if u[0]==v[0] or u[-1]==v[-1]: continue
                a=u.count('f')-v.count('f'); b=u.count('g')-v.count('g')
                if a==0 and b==0: ws=[(1,1)]
                elif a*b<0: g=math.gcd(a,b); ws=[(abs(b)//g,abs(a)//g)]
                else: continue
                for p,q in ws:
                    Pu,N=poly(u,p,q,'f');Pv,M=poly(v,p,q,'f'); assert N==M
                    A=[Pu.get(j,0)-Pv.get(j,0) for j in range(N)]
                    while A and A[-1]==0: A.pop()
                    count+=1
                    C=divide(A,[1]*q)
                    D=len(C)-1
                    if D!=N-p-q+1 or abs(C[0])!=1 or abs(C[-1])!=1: bad+=1
                    seen.setdefault(D,set()).add((''.join(u),''.join(v)))
print('laws',count,'exceptions',bad)
for D in (0,1): print('degree',D,sorted(seen[D])[:12])
print({D:len(s) for D,s in seen.items()})
# Equal lengths, p = q = 1: f(a,y) = (a+1,y), g(a,y) = (a+1,y+s_a); s from its first D values by the recurrence of the law; check of the law.
import random
random.seed(2); tested=0
for D in (2,3,4,5):
    for u,v in sorted(x for x in seen[D] if len(x[0])==len(x[1]))[:20]:
        n=len(u); c=[(u[j]=='g')-(v[j]=='g') for j in range(n)]
        s=[Fraction(random.randint(-9,9)) for _ in range(n-1)]
        while len(s)<40: s.append(-sum(c[j]*s[len(s)-n+1+j] for j in range(n-1))/c[n-1])
        assert all(sum(s[a+j] for j in range(n) if u[j]=='g')==sum(s[a+j] for j in range(n) if v[j]=='g') for a in range(40-n))
        tested+=1
print('structures checked',tested)
