# least final counter for tapes below w^3, counter raised by rule 3 only. Numbers in hereditary base 2, so towers can be compared exactly.
import sys,functools
sys.setrecursionlimit(10**5)
@functools.total_ordering
class N:
    __slots__=('e','h')
    def __init__(s,e): s.e=tuple(e); s.h=hash(s.e)      # exponents, decreasing
    def __hash__(s): return s.h
    def __eq__(s,o): return s.h==o.h and s.e==o.e
    def __lt__(s,o):
        for a,b in zip(s.e,o.e):
            if a!=b: return a<b
        return len(s.e)<len(o.e)
    def __add__(s,o):
        r=sorted(s.e+o.e,reverse=True); i=len(r)-1; out=[]
        while r:
            a=r.pop()
            if r and r[-1]==a:
                r.pop(); b=a+ONE; j=len(r)
                while j>0 and r[j-1]<b: j-=1
                r.insert(j,b)
            else: out.append(a)
        return N(reversed(out))
    def small(s,lim=64):
        t=0
        for a in s.e:
            b=a.small(6)
            if b is None: return None
            t+=2**b
        return t if t<2**lim else None
    def __repr__(s):
        v=s.small()
        return str(v) if v is not None else '+'.join('2^(%r)'%a if a.small() is None else '2^%r'%a for a in s.e[:2])+('+..' if len(s.e)>2 else '')
ZERO=N(()); ONE=N((ZERO,))
def num(n): return N(num(i) for i in range(n.bit_length()-1,-1,-1) if n>>i&1)
# a tape: (d,c,m) = w^2 d + w c + m,  d,c small ints, m : N
CAP=40
class Cap(Exception): pass
def expose(d,c,k):     # limit w^2 d + w c at counter k: all limit steps
    n=k+ONE
    if c: return (d,c-1,N((n,)))
    v=n.small()
    if v is None or 2**v>CAP: raise Cap
    return (d-1,2**v-1,N((n,)))
def total(k,s):
    for t in s: k=k+t[2]
    return k
def settle(s,k): return tuple(expose(d,c,k) if m==ZERO and (d or c) else (d,c,m) for d,c,m in s)
def play(s,k,rule):
    s=settle(s,k); o=[]
    while any(d or c for d,c,m in s):
        i=rule(s); d,c,m=s[i]; k=k+m; s=settle(s[:i]+((d,c,ZERO),)+s[i+1:],k); o.append(i)
    return total(k,s),o
def alone(d,c,m,k): return play(((d,c,m),),k,lambda s:0)[0]
def least(s,k):
    best=[None,None]
    def go(s,k,o):
        L=total(k,s)
        if best[0] is not None and not L<best[0]: return
        live=[i for i,(d,c,m) in enumerate(s) if d or c]
        if not live:
            best[0]=L; best[1]=o; return
        for i in live:
            d,c,m=s[i]; q=k+m
            try: t=settle(s[:i]+((d,c,ZERO),)+s[i+1:],q)
            except Cap: capped.append((s,k,i)); continue
            go(t,q,o+[i])
    go(settle(s,k),k,[]); return best
capped=[]
greatest=lambda s:max((i for i in range(len(s)) if s[i][0] or s[i][1]),key=lambda i:(s[i][0],s[i][1],REV(s[i][2])))
@functools.total_ordering
class REV:
    def __init__(s,x): s.x=x
    def __eq__(s,o): return s.x==o.x
    def __lt__(s,o): return o.x<s.x
tail=lambda s:min((i for i in range(len(s)) if s[i][0] or s[i][1]),key=lambda i:(s[i][2],REV((s[i][0],s[i][1]))))
if __name__=='__main__':
    bad1=[];bad2=[];n=0
    for k in (0,1):
      for c1 in range(1,4):
       for c2 in range(1,c1+1):
        for m1 in range(4):
         for m2 in range(4):
          s=((0,c1,num(m1)),(0,c2,num(m2))); L,o=least(s,num(k)); n+=1
          if play(s,num(k),greatest)[0]!=L: bad1.append((c1,m1,c2,m2,k,L,o))
          if play(s,num(k),tail)[0]!=L: bad2.append((c1,m1,c2,m2,k,L,play(s,num(k),tail)[0]))
    print('pairs',n,'greatest limit part fails',len(bad1),bad1[:3]); print('least tail fails',len(bad2),bad2[:3])
    bad=[];n=0
    import itertools
    for k in (0,1):
      T=[(0,c,num(m)) for c in range(1,3) for m in range(3)]
      for s in itertools.combinations_with_replacement(T,3):
        L,o=least(s,num(k)); n+=1
        if play(s,num(k),greatest)[0]!=L: bad.append((s,k,L,o))
    print('triples',n,'greatest limit part fails',len(bad),bad[:2])
    for c in range(1,9):
        for m1,m2 in ((1,1),(1,2),(2,1)):
            capped.clear()
            s=((1,0,num(m1)),(0,c,num(m2))); L,o=least(s,ZERO)
            try: g=play(s,ZERO,greatest)[0]
            except Cap: g='cap'
            print('w^2+%d , w%d+%d'%(m1,c,m2),'least',str(L)[:60],'order',''.join(map(str,o)),'rule attains',g==L,'capped',len(capped))
