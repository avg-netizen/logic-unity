"""The translation 'near': a column of label v > 0 shares the level of the nearest row-0 ancestor with the same label above its row-1 parent; else it opens a level.
options: p0 = where a label-0 column points (last/first row of its parent), pn = the same for a level node, tail = root row after a node.
usage: near.py L [N rows of matrix = 2]"""
import sys; sys.path.insert(0,'.')
from tp import *
from maps import member
import itertools,time
def build(A,p0,pn,tail):
    par=parents(A); rows=[]; adr={}; ptr={}; lev={}; last={}
    def add(*r): rows.append(r); return 3+len(rows)
    for i,(x,y) in enumerate(A):
        D=par[0][i]; R=par[1][i]; k=4+len(rows)
        if y==0:
            j=3 if D<0 else (last if p0=='last' else adr)[D]
            adr[i]=last[i]=add(0,1,2,j,k,k+1); ptr[i]=j; continue
        E=D
        while E!=R and A[E][1]!=y: E=par[0][E]
        if E!=R:
            a,b,c=lev[i]=lev[E]; j=(last if pn=='last' else adr)[D]
            if j<=c: adr[i]=last[i]=add(a,b,c,k,k+1)
            else:
                adr[i]=last[i]=add(a,b,c,j,k,k+1)
                if tail: last[i]=add(a,b,c,k+1,k+2)
        else:
            if A[R][1]==0: xx,yy=ptr[R],adr[R]
            else: xx,yy=lev[R][2],last[R]
            adr[i]=add(xx,yy,k,k+1); lev[i]=(xx,yy,k); last[i]=add(xx,yy,k,k+1,k+2)
    if any(a>=b for r in rows for a,b in zip(r,r[1:])): return None
    return T(*rows)
def test(st,f,show=True):
    im={A:f(A) for A in st}; no=[A for A in st if im[A] is None or not B.is_blp(im[A])]
    ks=[A for A in st if A not in no]; bad=[]
    for a,b in zip(ks,ks[1:]):
        v=cmp(im[a],im[b])
        if v==-1 and norm(im[a])[0]==norm(im[b])[0]: v='equal'
        if v!=-1: bad.append((max(len(a),len(b)),len(a)+len(b),v,a,b))
    reach=[0,0,None]
    for A in ks:
        for n in (1,2):
            C=expand(A,n)
            if not C or C==A[:-1] and n==2: continue
            t=f(C)
            if t is None: continue
            u=member(t,im[A],3)
            reach[0 if u else 1]+=1
            if not u and (reach[2] is None or len(A)<len(reach[2][0])): reach[2]=(A,n,u)
    return no,bad,reach,im
if __name__=='__main__':
    L=int(sys.argv[1]); st=sorted({A for n in range(1,L+1) for A in standard(2,n)})
    for o in itertools.product(('last','adr'),('last','adr'),(0,1)):
        no,bad,re,im=test(st,lambda A:build(A,*o))
        print('==',o,len(st),'no tape',len(no),ms(min(no,key=len)) if no else '','| neighbours not increasing',len(bad),'| expansions reached',re[0],'not',re[1],(ms(re[2][0]),re[2][1:]) if re[2] else '')
        if bad:
            _,_,v,a,b=min(bad,key=lambda x:x[:2]); print('   ',v,ms(a),'<',ms(b),'->',sh(im[a]),' | ',sh(im[b]))
