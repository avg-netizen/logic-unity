"""Notations below e0: descending tuples of exponents. w^(b+1)[n]=w^b*n, w^l[n]=w^(l[n]).
1. transcripts (S/L) with the constant answer 2 are different, 2. undo gives the notation back, 3. two lengths are enough,
4. sequences without the Bachmann property: w^3 and w^2+1 have equal lengths for every n."""
import functools
def move(x,n):
    e=x[-1];r=x[:-1]
    if e==():return 'S',r
    k,d=move(e,n)
    return 'L',r+((d,)*n if k=='S' else (d,))
def nf(k):
    @functools.lru_cache(None)
    def go(k):
        o=[()] if k==0 else []
        for a in range(1,k+1):
            for e in go(a-1):
                for r in go(k-a):
                    if not r or not lt(e,r[0]):o.append((e,)+r)
        return o
    return go(k)
def lt(a,b):
    for x,y in zip(a,b):
        if x!=y:return lt(x,y)
    return len(a)<len(b)
def up(z):
    """the limit x with x[2]=z, or None"""
    if not z:return None
    d=z[-1]
    if len(z)>1 and z[-2]==d:return z[:-2]+(d+((),),)
    l=up(d)
    if l is None:return None
    x=z[:-1]+(l,)
    return x if len(x)<2 or not lt(x[-2],x[-1]) else None
def play(x,n,cap):
    t=''
    while x and len(t)<cap:
        k,x=move(x,n);t+=k
    return t if not x else None
cap=3000;seen={};bad=und=tot=cut=0
for k in range(0,9):
    for x in nf(k):
        t=play(x,2,cap)
        if t is None:cut+=1;continue
        tot+=1
        if t in seen:bad+=1
        seen[t]=x
        z=()
        for c in reversed(t):z=z+((),) if c=='S' else up(z)
        und+=z!=x
print('transcripts',tot,'equal',bad,'undo wrong',und,'too long',cut)
two={};b2=c2=0
for k in range(0,6):
    for x in nf(k):
        a=play(x,1,cap);assert len(a)==k
        t=play(x,k+1,4000)
        if t is None:c2+=1;continue
        if (k,len(t)) in two:b2+=1
        two[k,len(t)]=x
print('two lengths: names',len(two),'equal',b2,'too long',c2)
def L(x,n): # (a,b,c)=w^2*a+w*b+c, 'T'=w^3
    c=0
    while x!=(0,0,0):
        c+=1
        if x=='T':x=(n+2,0,0)
        elif x[2]:x=x[:2]+(x[2]-1,)
        elif x[1]:x=(x[0],x[1]-1,n)
        else:x=(0,n,0) if x[0]>1 and n<x[0] else (x[0]-1,n,0)
    return c
print('w^3 against w^2+1',all(L('T',n)==L((1,0,1),n) for n in range(40)))
