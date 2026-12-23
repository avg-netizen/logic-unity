# all plays on tuples of ordinals below w^w (coefficient tuples, lowest exponent first), counter raised by successor steps only; w^(e+1)[k] = w^e * 2^(k+1)
import sys
from functools import lru_cache
sys.setrecursionlimit(10**6)
def st(a,k):
    a=list(a)
    if a[0]: a[0]-=1; return tuple(a),k+1
    e=next(i for i,c in enumerate(a) if c)
    a[e]-=1; a[e-1]+=2**(k+1); return tuple(a),k
def H(a,k):
    e=0
    while any(a):
        if a[0]: k+=a[0]; a=(0,)+tuple(a[1:]); continue
        a,k=st(a,k)
    return k
def nsum(s): return tuple(map(sum,zip(*s)))
def strat(s,k,f):
    i=0
    while any(any(a) for a in s):
        live=[j for j,a in enumerate(s) if any(a)]
        j=f(i,s,live); 
        if j not in live: j=live[0]
        a,k=st(s[j],k); s=s[:j]+(a,)+s[j+1:]; i+=1
        if k>10**5: return None
    return k
low=lambda a: next(i for i,c in enumerate(a) if c)
S={'left':lambda i,s,l:0,'right':lambda i,s,l:len(s)-1 if len(s)-1 in l else l[0],'alt':lambda i,s,l:i%len(s),
   'least last part':lambda i,s,l:min(l,key=lambda j:low(s[j])),'greatest last part':lambda i,s,l:max(l,key=lambda j:low(s[j]))}
def allp(s,k):
    @lru_cache(None)
    def go(s,k):
        if not any(any(a) for a in s): return frozenset([k])
        r=set()
        for j,a in enumerate(s):
            if any(a):
                b,m=st(a,k); r|=go(tuple(sorted(s[:j]+(b,)+s[j+1:])),m)
        return frozenset(r)
    return go(tuple(sorted(s)),k)
W=(0,1,0); W1=(1,1,0); W2=(0,0,1); WW=(0,2,0); T=(2,0,0)
nm={W:'w',W1:'w+1',W2:'w^2',WW:'w2',T:'2'}
if __name__=='__main__':
    for s in [(W,W),(W1,W),(W,W1),(W1,W1),(W,T),(T,W),(WW,W),(W2,T),(T,W2),(W2,W),(W,W2),(W,W,W)]:
        for k in (0,1):
            v={n:strat(s,k,f) for n,f in S.items()}
            bound = H(nsum(s),k) if v['least last part'] is not None else None
            a=None
            if bound is not None and bound<=300:
                a=allp(s,k); assert max(a)==bound
            print(' , '.join(nm[x] for x in s),'k=%d'%k,v,'H(natural sum)=',bound,'' if a is None else 'all plays: min %d max %d, %d values'%(min(a),max(a),len(a)))
