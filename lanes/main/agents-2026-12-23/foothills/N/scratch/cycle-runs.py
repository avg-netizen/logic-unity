# cycle-runs.py MODE SEED SECONDS [VERSION]: tests for `good` of cycle-normal.py (table 0 -> 1 -> 2 -> 0).
#  runs: random runs from 3^m: every row met is good, every call falls.   mix: random rows that repeat parts of themselves; good rows only: calls stay good, good = standard.
#  steer: is every row that a run reaches found by the steering in cycle-normal.py?
#  old: runs from 3^m, does the ordinal value of disjoint-veb18.py fall?
#  value N: all good rows with at most N points in the order as written; is the ordinal value of disjoint-veb18.py strictly increasing?
import sys, random, time, importlib.util
mode,seed,sec=sys.argv[1],int(sys.argv[2]),float(sys.argv[3])
def load(f,argv):
    old=sys.argv; sys.argv=argv; sp=importlib.util.spec_from_file_location(f[:-3].replace('-','_'),f); w=importlib.util.module_from_spec(sp); sp.loader.exec_module(w); sys.argv=old; return w
c=load('cycle-normal.py',['x','0']); c.good=(c.good1,c.good2,c.good)[int(sys.argv[4])-1] if len(sys.argv)>4 else c.good; random.seed(seed); end=time.time()+sec
def parse(s):
    st=[[]]
    for ch in s:
        if ch=='(': st.append([])
        elif ch==')': X=tuple(st.pop()); k,_=st[-1].pop(); st[-1].append((k,X))
        else: st[-1].append((int(ch),()))
    return tuple(st[0])
bad=[]; met=calls=big=0
def test(r):
    global calls
    ys=[]
    for n in (0,1,2):
        y=c.call(r,n); calls+=1; ys.append(y)
        if not y<r or c.size(y)<250 and not c.good(y): bad.append((c.size(r),c.show(r),c.show(y)))
    return ys
if mode=='runs':
    while time.time()<end:
        r=((3,()),)*random.randint(1,4); p=random.choice((.3,.5,.7)); lim=random.choice((20,40,80))
        for _ in range(600):
            if not r or time.time()>end: break
            met+=1; big=max(big,c.size(r))
            if not c.good(r): bad.append((c.size(r),c.show(r),'itself')); break
            ys=test(r); z=[y for y in ys[1:] if c.size(y)<=lim]; r=random.choice(z) if z and random.random()<p else ys[0]
    print('runs from 3^m: rows',met,'greatest',big,'calls',calls,'bad',len(bad))
if mode=='mix':
    def rnd(d,pool,top=3):
        r=()
        for _ in range(random.randint(1,3)):
            k=random.choice((0,1,2,3)); z=random.random()
            X=() if k==3 else random.choice(pool) if pool and z<.45 else rnd(d-1,pool) if d and z<.9 else ()
            r+=((k,X),)
        r=tuple(sorted(r,reverse=True)); pool.append(r); return r
    tried=st=0; diff={}
    while time.time()<end:
        r=rnd(4,[]); tried+=1
        if c.size(r)>60 or c.size(r)<7: continue
        g=c.good(r); t=c.standard(r) if c.size(r)<=16 else None
        if t is not None: st+=1; diff.setdefault((t,g),[]).append((c.size(r),c.show(r)))
        for _ in range(12):
            if not g or not r or c.size(r)>90: break
            met+=1; r=random.choice(test(r))
    print('random rows',tried,'compared with standard',st,'good rows met',met,'calls',calls,'bad',len(bad)); print('  (standard, good):',{k:(len(v),min(v)) for k,v in diff.items()})
if mode=='steer':                                                           # rows met in runs from 3^m, at most 30 points: does the steering of cycle-normal.py find each of them?
    seen=set()
    while time.time()<end:
        r=((3,()),)*random.randint(1,4); p=random.choice((.1,.3,.5))
        for _ in range(300):
            if not r or time.time()>end: break
            if c.size(r)<=30 and r not in seen:
                seen.add(r)
                if c.standard(r) is not True: bad.append((c.size(r),c.show(r),str(c.standard(r))))
            z=[y for y in (c.call(r,1),c.call(r,2),c.call(r,3)) if c.size(y)<=30]; r=random.choice(z) if z and random.random()<p else c.call(r,0)
    print('rows reached from 3^m',len(seen),'not found by steering',len(bad))
if mode=='old':                                                             # runs from 3^m: does the value of disjoint-veb18.py fall?
    w=load('disjoint-veb18.py',['x','1:1,2:2,3:0','-','0','0'])
    while time.time()<end:
        r=((3,()),)*random.randint(1,4); p=random.choice((.3,.5,.7)); lim=random.choice((20,40,80))
        for _ in range(400):
            if not r or time.time()>end: break
            met+=1; big=max(big,c.size(r)); a=w.v(r); ys=[c.call(r,n) for n in (0,1,2)]
            for y in ys:
                if c.size(y)<250:
                    calls+=1
                    if w.ct(w.v(y),a)>=0: bad.append((c.size(r),c.show(r),c.show(y)))
            z=[y for y in ys[1:] if c.size(y)<=lim]; r=random.choice(z) if z and random.random()<p else ys[0]
        for g in vars(w).values():
            if hasattr(g,'cache_clear') and g.__name__ not in('forests','deep'): g.cache_clear()
    print('value of disjoint-veb18 on runs from 3^m: rows',met,'greatest',big,'calls',calls,'not falling',len(bad))
if mode=='value':
    w=load('disjoint-veb18.py',['x','1:1,2:2,3:0','-','0','0'])
    for s in ('30(31(2(3)1))','30(2(2(3)0(3)10(0)))'): print(s,'good',c.good(parse(s)),'standard',c.standard(parse(s)))
    L=sorted(r for n in range(seed+1) for r in c.rows(n) if c.good(r))
    for a,b in zip(L,L[1:]):
        if w.ct(w.v(a),w.v(b))>=0: bad.append((c.size(b),c.show(b),'not above '+c.show(a)))
    print('good rows',len(L),'neighbours where the value does not grow',len(bad))
for b in sorted(bad)[:8]: print('  ',*b)
