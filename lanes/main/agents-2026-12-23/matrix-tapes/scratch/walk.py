"""long walks: at a limit m is 0, 1 or 2 at random, with a chosen weight for 0; reports the first tape that represents A[n]"""
import sys,random,time; sys.path.insert(0,'.')
from rep import *
a=lambda t:tuple(tuple(map(int,c)) for c in t.split())
def walk(A,n,sec,cap=140,steps=3000,start=None,rng=random):
    C=expand(A,n);s=shape(C);t0=time.time();f=start or build(A);tries=0
    while time.time()-t0<sec:
        p=f;tries+=1; w=rng.choice((0.2,0.5,0.8)); first=rng.choice((1,2))
        for k in range(steps):
            c=B.case(p); m=0
            if c=='limit': m=first if k<4 or rng.random()>w else 0
            if c=='limit' and rng.random()<.1: m=2
            p=call(p,m)
            if p is None or len(p[0])>cap or len(p[0])<3+len(C): break
            if represents(p,C,s): return p,tries,k
            if time.time()-t0>sec: break
    return None
if __name__=='__main__':
    for x in sys.argv[1:]:
        t,n,sec=x.split(':');A=a(t);r=walk(A,int(n),float(sec)); print(ms(A),n,'[n]=',ms(expand(A,int(n))),'found %d rows, step %d'%(len(r[0][0]),r[2]) if r else 'not found',flush=True)
        if r and len(r[0][0])<24: print('   ',sh(r[0]))
