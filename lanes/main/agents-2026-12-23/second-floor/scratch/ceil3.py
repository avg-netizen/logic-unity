# ceil3.py: rows of any width over P, over P(4,5,6,7) and over D_2: which of these tapes does the next chain tape reach, and which reach it ?
from rules import *
from fam import D
from over import rc
from ceil import wide
def ok(X):
    try: return stable(X)
    except Exception: return False
def sh2(X,k): return show(X)[len(show(D(k)))+1:]
if __name__=='__main__':
    for k in (1,2):
        a=2*k+2; T=D(k); G=T+[((a,a+1,a+2,a+3),1)]
        for nm,Z,w in (('D_%d'%k,T,2*k+6),('D_%d + pair'%k,G,2*k+7)):
            n=len(Z)+1; R=[r for r in wide(n,w) if ok(Z+[r])]
            dn=[r for r in R if isinstance(rc(D(k+1),Z+[r],2500),int)]; up=[r for r in R if isinstance(rc(Z+[r],D(k+1),2500),int)]
            up3=[r for r in R if isinstance(rc(Z+[r],D(k+2),2500),int)]; dn3=[r for r in up if isinstance(rc(D(k+2),Z+[r],2500),int)]
            pair=[r for r in R if isinstance(rc(Z+[r],G,2500),int)] if Z is T else []
            print(nm,'stable rows',len(R),'| reached from D_%d:'%(k+1),len(dn),'| reach D_%d:'%(k+1),up,'| of these reached from D_%d:'%(k+2),dn3,'| reach D_%d:'%(k+2),up3,'| reach D_%d + pair:'%k,pair,flush=True)
