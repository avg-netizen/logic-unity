# Longer tests for walls-size4.py: random forests of size 6 to 14, runs with n in 0..3; every call must lower the value.
import sys, random, importlib.util
sp=importlib.util.spec_from_file_location('w',sys.path[0]+'/walls-size4.py'); w=importlib.util.module_from_spec(sp); sp.loader.exec_module(w)
import time; random.seed(int(sys.argv[1])); T=time.time()+float(sys.argv[2])
def rnd(n):
    r=()
    while n:
        m=random.randint(1,n); r+=((random.choice((0,1,1,2,2)),rnd(m-1)),); n-=m
    return r
tot=bad=runs=0; mx=0
while time.time()<T:
    r=rnd(random.randint(6,14)); runs+=1
    for t in range(60):
        if not r or w.size(r)>300: break
        for y in w.calls(r,(0,1,2,3)):
            if w.size(y)>600: continue
            tot+=1; mx=max(mx,w.size(y))
            if w.ct(w.v(y),w.v(r))>=0:
                bad+=1
                if bad<6: print(w.show(r),'->',w.show(y))
        r=random.choice(list(w.calls(r,(1,1,2))))
print('runs',runs,'calls',tot,'greatest forest',mx,'not falling',bad)
