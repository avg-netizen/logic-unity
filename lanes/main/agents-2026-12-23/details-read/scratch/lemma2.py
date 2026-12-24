# Lemma 2 of look-std by brute force: X, X' finite orders 0..N-1, k different exponents of beta; all low sets
from itertools import combinations
def low(E,b,N):
    E=set(E); return all(f in E or any(f<x<=e for x in b) for e in E for f in range(e))
def gaps(E,b):  # shape: number of elements of E in each gap of b
    c=sorted(b); return tuple(sum(1 for e in E if e not in b and sum(x<e for x in c)==i) for i in range(len(c)+1))
n=bad=neg=0
for N in range(1,6):
  for M in range(1,6):
    for k in range(0,3):
      for b in combinations(range(N),k):
        A=[E for r in range(k,N+1) for E in combinations(range(N),r) if set(b)<=set(E)]
        for b2 in combinations(range(M),k):
          B=[E for r in range(k,M+1) for E in combinations(range(M),r) if set(b2)<=set(E)]
          pr=[(E,F,low(E,b,N) and low(F,b2,M)) for E in A for F in B if gaps(E,b)==gaps(F,b2)]
          for (y,y2,l1) in pr:
            for (z,z2,l2) in pr:
              h=set(zip(y,y2))|set(zip(z,z2))
              ok=all((p<r)==(q<s) and (p==r)==(q==s) for p,q in h for r,s in h)
              if l1 and l2: n+=1; bad+=not ok
              else: neg+=not ok
print('cases',n,'failures',bad,'| failures without "low"',neg)
