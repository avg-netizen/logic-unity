"""the formula with three values for hydra_up2, checked on trees up to 9 points and on random larger ones"""
import sys,random; sys.path[:0]=['.','systems']
import findvalues as F, findmaps as M, hydra_up2 as H
A=F.A
def e(t):
    r=A.one
    for y in t: r=F.mulw(A.add(r,A.one),F.m1(e(y)))
    return r
def d(t):
    r=()
    for y in t: r=A.add(r,e(y))
    return r
def R(t):
    r=()
    for y in t: r=A.add(r,(d(y),))
    return r
R.busy=set()
T=M.Table(H,9,20000,6); n=0
for x in T.el: F.check(T,R,x,3); n+=1
r=random.Random(5); T.descend(r,400); m=0
for x in T.runs: F.check(T,R,x,3); m+=1
print(n,'trees,',m,'more on runs: no failure')
