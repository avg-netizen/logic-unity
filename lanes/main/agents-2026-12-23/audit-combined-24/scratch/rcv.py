"""rcv.py: the relation Rcm.RCv, written again from the Lean definitions (Sh, Nm, Fe, It, Kd, Pc, Ln, the seven pointers, Lv, Rot, CM), not from ptr.py.
Writes for each tape of FILE (lines: class, source) its node rows: kind, level, seven pointers; rcv.cpp decides RCv for all pairs.
use: rcv.py FILE OUT"""
import sys,os
F,OUT=sys.argv[1:3];S=os.path.dirname(os.path.abspath(__file__));sys.path.insert(0,os.path.join(S,'../../rows-cover/scratch'));sys.argv=[sys.argv[0]]
import skel
def read(U):
    # U: the rows without the first three; place = index + 4
    pl={i+4:list(r) for i,(r,_) in enumerate(U)};end=len(U)+4;Y=range(end)
    sh={};nm={};fe={}
    for y in range(end+2):
        r=pl.get(y)
        if r is None: sh[y]=4;nm[y]=0;fe[y]=0;continue
        e=lambda k:r[k] if k<len(r) else 0
        sh[y]=0 if e(0)==0 else 1 if len(r)<=4 else 2 if len(r)==5 else 3
        nm[y]=e(3) if e(0)==0 else e(2) if e(2)<y else e(1);fe[y]=e(0)
    N=lambda y:nm.get(y,0);H=lambda y:sh.get(y,4)
    fes={}
    for y in Y: fes[fe[y]]=y                     # the last row with this first entry
    It={y for y in Y if sh[y]==1 and H(N(y))==0 and H(y+1)==0}
    Kd={y for y in It if fes.get(y,-1)>y};Pc=It-Kd
    by={}
    for y in Y: by.setdefault(nm[y],[]).append(y)
    B=lambda x:by.get(x,[])
    cK2=lambda x,y:sh[y]==0 and nm[y]==x and any(z<y and sh[z]==0 and fe[z+1]==x for z in B(x))
    Ln={y for y in Y if sh[y]==0 and (H(N(y))!=1 or cK2(N(y),y))}
    mx=lambda l:max(l,default=None);mn=lambda l:min(l,default=None)
    ptr={}
    for x in It|Ln:
        p=[None]*7
        if x in Pc:
            p[0]=mx(y for y in B(nm[x]) if y<x and y in Pc)
            p[1]=mx(y for b in B(x) if True for a in B(b) if sh[b]==2 for y in B(a) if y in Pc)
        if x in It:
            n=mn(y for y in B(nm[x]) if y>x and y in It);p[2]=n if n in Kd else None
        if x in Kd:
            p[3]=mx(y for a in B(x) if fe[a+1]==x for y in B(a) if y in Pc)
            p[4]=mn(y for y in B(x) if cK2(x,y))
        if x in Ln:
            p[5]=mn(y for y in B(x) if sh[y]==0)
            p[6]=mn(y for y in B(nm[x]) if y>x and sh[y]==0)
        ptr[x]=p
    lv={x:mx(y for y in B(x) if sh[y]==3) for x in ptr}
    root=mx(y for y in B(4) if y in Pc)
    nodes=[];ix={}
    def go(x): # the rows at or below the root
        assert x not in ix;ix[x]=len(nodes);nodes.append(x)
        for p in ptr[x]:
            if p is not None: go(p)
    if root is not None: go(root)
    out=[]
    for x in nodes: out.append((0 if x in Pc else 1 if x in Kd else 2,-1 if lv[x] is None else lv[x]-x,*(-1 if p is None else ix[p] for p in ptr[x])))
    return out
if __name__=='__main__':
    bad=0;sys.setrecursionlimit(10000)
    with open(OUT,'w') as f:
        for l in open(F):
            c,q=l.split(' ',1);t=read(skel.rows(0,eval(q,{'s':'s'})));bad+=any(k<2 and v<0 for k,v,*_ in t)
            f.write(f"{c} {len(t)} "+' '.join(' '.join(map(str,x)) for x in t)+'\n')
    print('tapes with a piece or kid row without level:',bad)
