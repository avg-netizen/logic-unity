# order 2: w(i) for i = phi_z(x), 1 <= z < i, from Wilken's formulas (audit-wilken/scratch/w21.py), against
# i*w^z + i*z + w(last exponent of z) + w(d), d = depth = last exponent of x (0 where the enumeration moves by one)
import sys,os; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../audit-wilken/scratch'))
from small import *
import itertools
O1=Om(1)
pool=[Z,ONE,nat(2),nat(3),W,add(W,ONE),mul(W,nat(2)),exp(nat(2)),add(exp(nat(2)),W),exp(W),exp(add(W,ONE)),e0,add(e0,ONE),add(e0,W),mul(e0,nat(2)),mulp(e0,W),exp(add(e0,e0)),e1,ew,ew1,ew2,f20,add(f20,f20),fw0,fe]
n=bad=0; lim=0
for z,x in itertools.product(pool[1:],pool):
    D=mul(O1,z); a=th(add(D,x))
    if not (lt(z,a) and lt(x,a) and star(0,x) is not None): continue
    d=Z if issup(ONE,D,x) else logend(x)
    r=logend(z)
    c=S(mulp(a,exp(z)),mul(a,z),wall(r),wall(d))
    n+=1; lim+=(r!=Z)
    if c!=wall(a): bad+=1; print('BAD z',sh(z),'x',sh(x),'\n  prog',sh(wall(a)),'\n  law ',sh(c))
    elif x==Z and z in (mul(W,nat(2)),exp(nat(2)),exp(W),e0,mulp(e0,W)): N[a]='i'; print('z =',sh(z),': w(i) =',sh(wall(a)))
print('pairs',n,'limit z',lim,'differences',bad)
