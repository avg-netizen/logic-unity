# conditions (1)-(3) of log_rank for worms, trees (rightmost head), Goodstein; and the bound on how far one must look
import itertools, random
from far import *
def wb(x):
    if x[-1]==0: return x[:-1]
    return x[:len(x)-x[::-1].index(0)] if 0 in x else ()
def wc(x):
    if x[-1]==0: return ()
    y=x[len(x)-x[::-1].index(0):] if 0 in x else x
    return tuple(a-1 for a in y)
def chain(y,b,c,rk,stop):  # exponents of the blocks of y above stop
    r=[]
    while not stop(y):
        r.append(rk(c(y))); y=b(y)
    return r
def check(x,b,c,rk,call,zero,same,name):
    l=rk(x); u=b(x); e=rk(c(x))
    assert l==add(rk(u),w(e)),(name,x)
    lens=[]
    for n in range(4):
        y=call(x,n)
        ch=chain(y,b,c,rk,lambda z:same(z,u))
        assert all(d<e for d in ch),(name,x,n)
        assert rk(u)<=rk(y)<l
        if not zero(c(x)):
            v=rk(call(c(x),n)) ; big=max(ch) if ch else ()
            y2=call(x,n+1); ch2=chain(y2,b,c,rk,lambda z:same(z,u))
            assert sum(d>=v for d in ch)>=n+1 or any(d>v for d in ch2),(name,x,n,ch,v)
if __name__=='__main__':
    k=0
    for n in range(1,7):
        for x in itertools.product(range(3 if n>5 else 4),repeat=n):
            check(x,wb,wc,O,worm,lambda z:z==(),lambda a,b:a==b,'worm'); k+=1
    print('worms',k)
    k=0
    for n in range(1,9):
        for t in trees(n):
            check(t,lambda t:t[:-1],lambda t:t[-1],R,hyd,lambda z:z==(),lambda a,b:a==b,'tree'); k+=1
    print('trees',k)
    # Goodstein: (B,N); same = same hereditary form
    def low(x):
        B,N=x; e=0
        while N%B==0: N//=B; e+=1
        return e
    k=0
    for B in (2,3,4):
        for N in range(1,16 if B==2 else 27 if B==3 else 40):
            gb=lambda x:(x[0],x[1]-x[0]**low(x)); gc=lambda x:(x[0],low(x))
            call=lambda x,n:(x[0]+1+n,up(x[0],x[0]+1+n,x[1])-1)
            rk=lambda x:G(*x)
            check((B,N),gb,gc,rk,call,lambda z:z[1]==0,lambda a,b:rk(a)==rk(b),'G'); k+=1
    print('Goodstein',k)
    # bound: p = 0, q <= size+1; normal: q <= 1
    random.seed(1); worst={}
    for _ in range(4000):
        n=random.randint(4,9); x=tuple(random.randint(0,3) for _ in range(n)); l=O(x)
        if not lim(l): continue
        p,q=look(l,lambda n:O(worm(x,n)))
        assert p==0 and q<=len(x)+1 and (q<=1 or not wnormal(x))
        worst[n]=max(worst.get(n,0),q)
    print('random worms, largest q',sorted(worst.items()))
    for k in range(1,9):
        x=(1,)*k+(0,2); print(k,look(O(x),lambda n:O(worm(x,n))),end=' ')
    print()
