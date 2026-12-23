# ordinals below eps_0 as tuples of exponents, non-increasing; order = tuple order. sup of a sequence is guessed from its last values
from un import *
def oadd1(a): return a+((),)
def osup(v):
    v=list(v)
    if v[-1]==v[-2]:
        if max(v)!=v[-1]: raise Hard
        return v[-1]
    if not v[-3]<=v[-2]<v[-1] : raise Hard
    if v[-3]==v[-2]: raise Hard
    # common beginning of the last three
    d=0
    while all(len(x)>d for x in v[-3:]) and v[-3][d]==v[-2][d]==v[-1][d]: d+=1
    pre=v[-1][:d]; r=[x[d:] for x in v[-3:]]
    if r[1]==() : raise Hard
    e=[x[0] if x else None for x in r]
    if e[0] is None:
        # shape empty, e, ee : coefficient grows
        if e[1]==e[2]: return norm(pre+(oadd1(e[2]),))
        raise Hard
    if e[0]<e[1]<e[2]:
        return norm(pre+(osup(e),))
    if e[1]==e[2]: raise Hard
    raise Hard
def norm(a):
    x=a[-1]
    return tuple(y for y in a[:-1] if y>=x)+(x,)
mem={}
LIM=[300,3000,6]
class Out(Exception):pass
B=[0]
def rk(p,budget=None):
    if budget is not None: B[0]=budget
    ch=[];q=p;loc=0
    while q not in mem:
        B[0]-=1
        if B[0]<0 or len(q)>LIM[0]: raise Hard
        c=case(q)
        if c=='zero': mem[q]=();break
        if c=='limit':
            v=[rk(step(q,j)) for j in range(4)]
            mem[q]=osup(v);break
        ch.append((q,c));q=step(q,0)
    r=mem[q]
    for q,c in reversed(ch):
        if c=='successor': r=oadd1(r)
        mem[q]=r
    return r
def so(a):
    if a==():return '0'
    out=[];i=0
    while i<len(a):
        j=i
        while j<len(a) and a[j]==a[i]: j+=1
        e=a[i];c=j-i
        if e==(): out.append(str(c))
        else:
            b='w' if e==((),) else 'w^(%s)'%so(e)
            out.append(b+('*%d'%c if c>1 else ''))
        i=j
    return '+'.join(out)
