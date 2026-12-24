"""permrows.py: exact names, for maps of all kept rows, not only of events: conditions (1)-(4) of rows-cover and, for links, f(name i) = name f(i).
A link may go to a pad N of the last kid."""
import sys,os,itertools
H=os.path.dirname(os.path.abspath(__file__));sys.path.insert(0,os.path.join(H,'../../rows-recognized/scratch'))
import star
from star import rows,star as rd
sys.path.insert(0,os.path.join(H,'../../rows-cover/scratch'));import skel
def tape(p):
    n=len(p);return rows(0,('m','s','s',('s',),(0,)*n+tuple(1+x for x in p)))
def data(p):
    U=tape(p);keep,par,lab,dr=skel.forest(U);_,ev,nm=rd(U);n=len(p)
    links=[e for E in ev.values() for e in E][n:]
    return keep,par,lab,dr,nm,set(links)
def find(p,q,only=False):
    kU,pU,lU,dU,nU,LU=data(p);kV,pV,lV,dV,nV,LV=data(q);n=len(kU);m=len(kV);iU={k:i for i,k in enumerate(kU)};iV={k:i for i,k in enumerate(kV)}
    A=lambda P:[(lambda s,i:s)(anc(P,i),i) for i in range(len(P))]
    def anc(P,i):
        s=set();i=P[i]
        while i>=0: s.add(i);i=P[i]
        return s
    AU=A(pU);AV=A(pV);dead=set()
    def go(f):
        i=len(f)
        if i==n: return f
        for v in range(f[-1]+1 if f else 0,m-(n-i)+1):
            if lV[v]!=lU[i]: continue
            if any((s in AU[i])!=(f[s] in AV[v]) for s in range(i)): continue
            if dU[i] and pV[v]!=(f[pU[i]] if pU[i]>=0 else -1): continue
            if kU[i] in LU:
                if only and kV[v] not in LV: continue
                if nV[kV[v]]!=kV[f[iU[nU[kU[i]]]]]: continue
            g=go(f+[v])
            if g: return g
        return None
    f=go([]);return f and [(kU[i],kV[v]) for i,v in enumerate(f) if kU[i] in LU]
if __name__=='__main__':
    import perm
    for n in (2,3):
        for m in range(n,5):
            for p in itertools.permutations(range(n)):
                for q in itertools.permutations(range(m)):
                    a=perm.pat(p,q);b=bool(find(p,q));c=bool(find(p,q,True))
                    if c and not a: print('LINKS TO LINKS, map but no pattern',p,q)
                    if b and not a: print('map of rows but no pattern: p',p,'q',q,'p(1) names the last kid:',p[0]==n-1)
