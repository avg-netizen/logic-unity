# disjoint-long.py FILE TABLE VARIANT SEED SECONDS: random forests, rows 3 2^m 3 (with N for 3, N-1 for 2) and runs from them; all calls n = 0..3
import sys, random, time, importlib.util
f,T,V,seed,sec=sys.argv[1:6]; sys.argv=[f,T,V,'0','0']
sp=importlib.util.spec_from_file_location('w',f); w=importlib.util.module_from_spec(sp); sp.loader.exec_module(w)
random.seed(int(seed)); end=time.time()+float(sec); N=w.N; tot=bad=runs=mx=0; ex=[]
l=lambda k:((k,()),)
while time.time()<end:
    q=random.random()
    if q<.3: r=l(N)*random.randint(1,2)+l(N-1)*random.randint(0,5)+l(N)*random.randint(1,2)
    elif q<.5: r=tuple((random.choice([N,N,N-1,N-1]+list(range(N))),w.rnd(random.choice([0,0,0,1,2,3]))) for _ in range(random.randint(2,7)))
    else: r=w.rnd(random.randint(5,12))
    runs+=1
    for t in range(50):
        if not r or w.size(r)>160 or time.time()>end: break
        for y in w.calls(r,(0,1,2,3)):
            if w.size(y)>320: continue
            tot+=1; mx=max(mx,w.size(y))
            if w.ct(w.v(y),w.v(r))>=0: bad+=1; ex.append((r,y))
        r=random.choice([y for y in w.calls(r,(0,1,1,1,2))])
    if runs%50==0:
        for g in vars(w).values():
            if hasattr(g,'cache_clear') and g.__name__ not in('forests','deep'): g.cache_clear()
print(T,V,'runs',runs,'calls',tot,'greatest',mx,'not falling',bad)
for r,y in sorted(ex,key=lambda t:w.size(t[0]))[:4]: print('  ',w.show(r)[:150],'->',w.show(y)[:150])
