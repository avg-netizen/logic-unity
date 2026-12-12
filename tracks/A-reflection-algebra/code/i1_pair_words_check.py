"""Cross-check of the pair-letter word calculus (A-R728-732) against blp.py.

Letters: 0 = root, ('p', p) = limit node with source p, ('q', b, a) = the
four-entry row (b, a, i, i+1)/1. The word step must agree with the raw call
on every random allowed word. Run from this directory.
"""
import sys, random
sys.path.insert(0,'.')
from blp import *
# letters: 0 root, ('p',p), ('q',b,a)
def enc(w):
    rows=[(0,1,2),(0,1,2,3)]; steps=[1,1]
    for j,x in enumerate(w):
        i=j+3
        if x==0: rows.append((0,1,2,i,i+1)); steps.append(2)
        elif x[0]=='p': rows.append((0,1,2,x[1],i,i+1)); steps.append(3)
        else: rows.append((x[1],x[2],i,i+1)); steps.append(1)
    return tuple(rows),tuple(steps)
def ren(f,x):
    if x==0: return 0
    if x[0]=='p': return ('p',f(x[1]))
    return ('q',f(x[1]),f(x[2]))
def names(x):
    return [] if x==0 else list(x[1:])
def step(w,m):
    x=w[-1]; w0=w[:-1]
    if x==0: return w0
    if x[0]=='p':
        p=x[1]; U=w0[:p-3]; B=w0[p-3:]; out=list(U)
        for k in range(2**(m+1)):
            d=len(B)*k
            out+= [ren(lambda y: y if y<p else y+d, z) for z in B]
        return out
    b,a=x[1],x[2]; B=w0[a-3:]
    if any(b<y<a for z in B for y in names(z)): return w0
    d=len(B)
    return list(w0)+[ren(lambda y: y if y<b else (a if y<a else y+d), z) for z in B]
def rawstep(p,m):
    c=case(p)
    if c in('del','successor'): return delete(p),c
    if c=='M': return M(p),c
    if c=='limit': return E(p,m+1),c
    return None,c
def randword(n):
    w=[]
    for j in range(n):
        i=j+3; r=random.random()
        if j==0 or r<0.3: w.append(0)
        elif r<0.65 or i<5: w.append(('p',random.randrange(3,i)))
        else:
            a=random.randrange(4,i); b=random.randrange(3,a); w.append(('q',b,a))
    return w
random.seed(1); bad=0; cnt={}
for t in range(20000):
    w=randword(random.randrange(1,9)); m=random.randrange(0,2)
    p=enc(w); assert is_blp(p)
    q,c=rawstep(p,m); cnt[c]=cnt.get(c,0)+1
    z=step(w,m)
    if enc(z)!=q:
        bad+=1
        if bad<4: print('MISMATCH',w,m,c,show(p),'\n raw',show(q),'\n apc',show(enc(z)))
print('bad',bad,cnt)
