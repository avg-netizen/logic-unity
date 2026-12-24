# Notations below eps(K+1) over the canonical codes: atoms e_u for a code u, K above all of them, 0, and w^x + r in normal form.
# Map into the terms over c, g, h, f, where the two places of h may be exchanged. Test: images embedded => first <= second.
import sys,os,random
sys.argv=sys.argv[:1]
sys.path.insert(0,'../../wo-kruskal/scratch')
from qmap2 import *
from functools import cmp_to_key
random.seed(3)
H=lambda x,y:('h',x,y); C2=H(C,C)
Z=('0',); K=('K',)
@memo
def cm(a,b):                                       # comparison
    if a==b: return 0
    if a==Z: return -1
    if b==Z: return 1
    if a[0]!='w' and b[0]!='w':
        if K in (a,b): return 1 if a==K else -1
        return cmpE(a[1],b[1])
    if a[0]!='w': return -cm(b,a)
    if b[0]!='w': return 1 if cm(a[1],b)>=0 else -1    # w^x+r against an epsilon number b
    return cm(a[1],b[1]) or cm(a[2],b[2])
def eps(a): return a[0] in 'eK'
def lead(r): return r if eps(r) else r[1]
def om_(x,r):                                      # w^x + r if in normal form
    if r==Z and eps(x): return None
    return ('w',x,r) if r==Z or cm(x,lead(r))>=0 else None
@memo
def I(a):
    if a==Z: return C
    if a==K: return H(C2,C2)
    if a[0]=='e': return H(C,Q2(a[1]))
    return f(I(a[1]),I(a[2]),C)
@memo
def lx(s,t):                                       # embedding with exchange in h
    if s==C: return True
    if t==C: return False
    if any(lx(s,x) for x in t[1:]): return True
    return s[0]==t[0] and (all(lx(x,y) for x,y in zip(s[1:],t[1:])) or s[0]=='h' and lx(s[1],t[2]) and lx(s[2],t[1]))
U=small(1,4)[:40]
R=[Z,K]+[('e',u) for u in U]
B=R[:]
for _ in range(4000):
    a=om_(random.choice(B),random.choice(B))
    if a and len(str(a))<900: B.append(a)
B=list(set(B)); print('notations',len(B))
def run2(J,N):
    p=b=0
    for _ in range(N):
        x,y=random.choice(B),random.choice(B)
        if random.random()<.6:                     # change y in one place
            y=x; x=om_(y[1],random.choice(R)) if y[0]=='w' and random.random()<.5 else (om_(random.choice(B),y[2]) if y[0]=='w' else y)
            if x is None: continue
            if random.random()<.5: x,y=y,x
        if lx(J(x),J(y)): p+=1; b+=cm(x,y)>0
    return p,b
print('embedded, false:',run2(I,250000))
@memo
def I2(a):                                         # control: atoms without h
    if a==Z: return C
    if a==K: return H(C2,C2)
    if a[0]=='e': return Q2(a[1])
    return f(I2(a[1]),I2(a[2]),C)
@memo
def I3(a):                                         # control: K = h(c,c)
    if a==Z: return C
    if a==K: return C2
    if a[0]=='e': return H(C,Q2(a[1]))
    return f(I3(a[1]),I3(a[2]),C)
print('control, atoms not marked:',run2(I2,250000)); print('control, K = h(c,c):',run2(I3,250000))
