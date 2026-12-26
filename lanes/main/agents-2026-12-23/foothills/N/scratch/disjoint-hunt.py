# disjoint-hunt.py FILE TABLE SEED SECONDS: starts P 0(... parts of P ...) and runs from them, calls n = 1, 2; each failure is shrunk; prints the distinct small ones
import sys, random, time, importlib.util
f,T,seed,sec=sys.argv[1:5]; sys.argv=[f,T,'-','0','0']
sp=importlib.util.spec_from_file_location('w',f); w=importlib.util.module_from_spec(sp); sp.loader.exec_module(w)
random.seed(int(seed)); end=time.time()+float(sec); N=w.N; tot=bad=0; small={}
def failing(r,ns=(1,2)):
    for y in w.calls(r,ns):
        if w.size(y)<260 and w.ct(w.v(y),w.v(r))>=0: return y
def less(r):
    for i,(k,X) in enumerate(r):
        yield r[:i]+r[i+1:]
        if X: yield r[:i]+X+r[i+1:]
        for Y in less(X): yield r[:i]+((k,Y),)+r[i+1:]
def shrink(r):
    go=True
    while go:
        go=False
        for s in sorted(set(less(r)),key=w.size):
            if s and failing(s): r=s; go=True; break
    return r
n=0
while time.time()<end:
    P=tuple((random.choice([N,N-1,N-1]+list(range(N))),w.rnd(random.choice([0,1,1,2]))) for _ in range(random.randint(1,3)))
    def mix(d):
        r=()
        for _ in range(random.randint(1,3)):
            z=random.random()
            r+=random.choice([P,P[:1],P[-1:]]) if z<.5 else ((random.choice(list(range(N+1))),mix(d-1) if d and z<.85 else ()),)
        return r
    r=P+((random.randrange(N),mix(2)),)
    for t in range(12):
        if not r or w.size(r)>110 or time.time()>end: break
        tot+=1; y=failing(r)
        if y:
            bad+=1
            if len(small)<12 and w.size(r)<70: q=shrink(r); small[w.show(q)]=w.show(failing(q))
            break
        r=random.choice(list(w.calls(r,(0,1,1))))
    n+=1
    if n%60==0:
        for g in vars(w).values():
            if hasattr(g,'cache_clear') and g.__name__ not in('forests','deep'): g.cache_clear()
print(f,T,'forests tested',tot,'failing',bad)
for a in sorted(small,key=len): print('  ',a,' -> ',small[a])
