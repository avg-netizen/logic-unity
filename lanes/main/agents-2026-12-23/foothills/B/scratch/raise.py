"""Words over the naturals, first letter 0, copies raised.  Last letter a>0: p = last letter < a, jump j = a-p.
Choose c = p or an ancestor of p;  h c t' a -> h (c t') (c t')+d (c t')+2d ...,  d = a-1-c.
A. raising keeps all jumps, the top of each copy gets jump j-1.
B. c = p always: the value v (Veblen terms) falls with every step.
C. c too far back: runs without end."""
import random, itertools
def par(w,i):
    for q in range(i-1,-1,-1):
        if w[q]<w[i]: return q
    return None
def jump(w,i):
    q=par(w,i); return w[i]-w[q] if q is not None else w[i]+1
def step(w,n,c):
    a=w[-1]; t=w[c:-1]; d=a-1-w[c]
    return w[:c]+sum((tuple(x+i*d for x in t) for i in range(n)),())
# --- Veblen terms: a value is a tuple of (d,b) = phi_d(b), non-increasing
ONE=((0,()),)
def cmp1(s,t):
    (a,x),(b,y)=s,t
    if a==b: return cmp(x,y)
    if a<b: return cmp(x,(t,))
    return cmp((s,),y)
def cmp(x,y):
    for s,t in zip(x,y):
        c=cmp1(s,t)
        if c: return c
    return (len(x)>len(y))-(len(x)<len(y))
def add(x,y):
    if not y: return x
    return tuple(s for s in x if cmp1(s,y[0])>=0)+y
def ph(d,b):  # normal form of phi_d(b)
    if len(b)==1 and b[0][0]>d: return b
    return ((d,b),)
def top(d,x): # greatest g with phi_d(g) <= x, or None
    if not x: return None
    a,b=x[0]
    if a==d: return b
    if a>d: return (x[0],)
    return top(d,b)
def val(w,lo=0,hi=None):
    """value of the forest w[lo:hi]; jumps are taken in w"""
    hi=len(w) if hi is None else hi
    v=(); i=lo
    while i<hi:
        j=i+1
        while j<hi and w[j]>w[i]: j+=1
        s=val(w,i+1,j); d=jump(w,i); e=ph(0,s)
        if d==1: v=add(v,e)
        else:
            g=top(d-1,v)
            if g is None: ix=() if e==ONE else e     # -1 + omega^s
            else: ix=add(g,e)
            v=ph(d-1,ix)
        i=j
    return v
def words(r,top_):
    for x in itertools.product(range(top_+1),repeat=r-1): yield (0,)+x
if __name__=="__main__":
    ca=cb=bad=0; random.seed(1)
    pool=[w for r in range(2,7) for w in words(r,4)]
    for w in pool:
        if w[-1]==0: continue
        p=par(w,len(w)-1); c=p
        while c is not None:
            for n in (2,3):
                y=step(w,n,c); L=len(w)-1-c; m=len(w)-1
                for i in range(1,n):
                    for q in range(L):
                        ca+=1; want=jump(w,len(w)-1)-1 if q==0 else jump(w,c+q)
                        if q==0 and want==0: want=jump(w,p) # a jump 1: the copy stands beside p
                        if jump(y,m+(i-1)*L+q)!=want: bad+=1
            c=par(w,c)
        for n in (1,2,3):
            y=step(w,n,p); cb+=1
            if cmp(val(y),val(w))>=0: print("value does not fall",w,n,y); bad+=1
        if cmp(val(step(w,3,p)),val(step(w,2,p)))<=0: print("not growing",w); bad+=1
    print("A checks",ca,"B checks",cb,"bad",bad)
    for w in [(0,2),(0,2,2),(0,2,3),(0,2,4),(0,3)]: print(w,val(w))
    # C: jump 1, one ancestor too far:  0 1^m 2 -> ... -> 0 1^(m+1) 2
    for m in range(1,6):
        w=(0,)+(1,)*m+(2,); y=step(w,2,0); assert y[:m+3]==(0,)+(1,)*(m+1)+(2,)
    # C: jump 3, passing an ancestor with jump 2:  root (leaf 3, Y(2^m(leaf 3)))
    def W(m): return (0,3)+tuple(2*i for i in range(1,m+2))+(2*(m+1)+3,)
    for m in range(0,6):
        w=W(m); y=step(w,2,0); k=len(W(m+1)); print(w,"->",y[:k], y[:k]==W(m+1))
