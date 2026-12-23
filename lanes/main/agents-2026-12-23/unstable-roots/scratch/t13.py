from ord import *
from t12 import T
import contextlib
LIM[0]=300
P=T('(1,3,4)/1 (1,3,4,5)/1 (0,2,3,4,5,6)/2 (0,1,2,6,7)/2 (0,1,2,5,6,7,8)/3')
out=[]
for r in rows(8):
    V=P+(r,)
    if case(V)!='M': continue
    try:v=rk(V,8000)
    except(Hard,RecursionError):continue
    x=V;n=0
    while case(x)!='zero' and case(x)!='limit': x=step(x,0);n+=1
    out.append((v,n,show((base+(r,))),case(x)))
out.sort();print(len(out),[(so(a),b,c,d) for a,b,c,d in out[:6]])
def cnt(P):
    n=0
    while case(P)!='zero':
        if case(P)=='limit': return None
        P=step(P,0);n+=1
    return n
print(cnt(P),cnt(comp(P)))
