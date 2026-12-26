"""Completeness for ladder2: python3 onto2.py N m L K: is every normal term with <= K signs below the value of (0,N) hit by a word?"""
import sys
from ladder2 import *
from onto import terms, allnf
N,m,L,K=[int(x) for x in sys.argv[1:]]
W=words(N,m,L); V={}; dbl=nn=0
for w in W:
    v=value(w,m); dbl+=v in V; V[v]=w; nn+=not allnf(v)
W.sort(); wrong=sum(cmp(value(a,m),value(b,m))>=0 for a,b in zip(W,W[1:]))
top=value((0,N),m); T=[t for k in range(1,K+1) for t in terms(k) if all(s[0]==0 for s in t) and cmp(t,top)<0]
mi=[t for t in T if t not in V]
print("N",N,"m",m,"L",L,"words",len(W),"wrong",wrong,"not normal",nn,"double",dbl,"terms",len(T),"missing",len(mi),[show(t) for t in mi[:4]],"top",show(top))
