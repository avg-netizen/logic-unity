import sys,collections,time
sys.path.insert(0,'/home/other/storage/projects/palace2/projects/logic-unity/tracks/A-reflection-algebra/code')
from blp import *
import blp as B
S=[((0,1,2),1),((0,1,2,3),1),((0,1,2,3,4),2)]
def T(*r): rs=S+list(r); return tuple(a for a,_ in rs),tuple(b for _,b in rs)
D=T(((2,3,4,5),1),((2,3,4,5,6),2),((4,5,6,7),1))
P=T(((2,3,4,5),1),((2,3,4,5,6),2))
def step(p):
    q=B.M(p) if hasattr(B,'M') else None
    return q
if __name__=='__main__':
    print([x for x in dir(B) if not x.startswith('_')])
    for name,p in (('P',P),('D',D)):
        print(name,B.is_blp(p),B.kind(p)); c=collections.Counter(); t=time.time(); n=0; mx=0
        while time.time()-t<20 and len(p[0])<3000:
            k=B.kind(p)
            if copied(p) is None and k!='zero': k='del'
            c[k]+=1; 
            if n<25: print('  ',k,' '.join('%s/%d'%(','.join(map(str,r)),l) for r,l in list(zip(*p))[3:]))
            if k in('successor','limit','zero'): 
                print('  stops at',k,len(p[0]),' '.join('%s/%d'%(','.join(map(str,r)),l) for r,l in list(zip(*p))[:12])); break
            p=delete(p) if k=='del' else B.M(p); n+=1; mx=max(mx,len(p[0]))
        print(' ',n,dict(c),'max rows',mx,'now',len(p[0]), 'rows starting 0,1,2:',sum(r[:3]==(0,1,2) for r in p[0]))
