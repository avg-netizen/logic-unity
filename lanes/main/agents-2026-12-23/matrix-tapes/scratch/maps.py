"""Natural translations of two-row standard matrices into tapes; tests: valid, below C (in the cone of C8), strictly increasing.
usage: maps.py L"""
import sys; sys.path.insert(0,'.')
from tp import *
def member(t,top,m=2,lim=4000):
    """is t reached from top? follow the largest tape that still agrees with t"""
    p=top;k=0
    while p!=t:
        k+=1
        if k>lim: return None
        n=0
        while n<min(len(p[0]),len(t[0])) and p[0][n]==t[0][n] and p[1][n]==t[1][n]: n+=1
        if n==len(p[0]): return False
        q=(p[0][:n+1],p[1][:n+1])        # drop the rows after the first difference
        if n==len(t[0]) :
            return True                  # t is a proper prefix of a reached tape
        r=call(q,m)
        if r is None or r[0][:n]!=q[0][:n] or len(r[0])<=n: return False
        p=r
    return True
def build(A,kind):
    """rows after the stem; row[i] = address of column i (its first row), ptr[i] = pointer of a label-0 column"""
    par=parents(A); rows=[]; adr={}; ptr={}; lev={}; last={}
    def add(*r): rows.append(r); return 3+len(rows)
    for i,(x,y) in enumerate(A):
        D=par[0][i]; R=par[1][i]; k=4+len(rows)   # address of the next row
        if y==0:
            j=3 if D<0 else adr[D]
            if kind in('near','lev','lab','dep','node') and D>=0 and A[D][1]>0: j=last[D]
            adr[i]=last[i]=add(0,1,2,j,k,k+1); ptr[i]=j; lev[i]=(0,1,2)
        elif kind=='flat' or R<0:
            if kind!='flat': return None
            adr[i]=add(ptr[R],last[R],k,k+1); last[i]=add(0,1,2,k,k+1,k+2); ptr[i]=k
        else:
            E=D
            while E!=R and A[E][1]!=y: E=par[0][E]
            shared={'near':E!=R,'lev':D!=R and A[D][1]==y,'lab':D!=R and A[D][1]==y,'node':D!=R and A[D][1]==y,'dep':False}[kind]
            if shared:
                F=E if kind=='near' else D; a,b,c=lev[F]; lev[i]=lev[F]
                if kind=='lev': adr[i]=last[i]=add(a,b,c,k,k+1)
                elif kind=='lab': adr[i]=last[i]=add(a,b,c,last[D],k,k+1)
                else:
                    adr[i]=add(a,b,c,last[D],k,k+1); last[i]=add(a,b,c,k+1,k+2)
            else:
                if A[R if kind!='dep' else D][1]==0: xx,yy=ptr[R if kind!='dep' else D],adr[R if kind!='dep' else D]
                else:
                    Q=R if kind!='dep' else D; xx,yy=lev[Q][2],last[Q]
                adr[i]=add(xx,yy,k,k+1); lev[i]=(xx,yy,k)
                last[i]=add(xx,yy,k,k+1,k+2)
    for r in rows:
        if any(a>=b for a,b in zip(r,r[1:])): return None
    return T(*rows)
if __name__=='__main__':
    L=int(sys.argv[1]); top=B.E(C8,3)
    for kind in sys.argv[2:] or('flat','near','lev','lab','node','dep'):
        st=sorted((A for n in range(1,L+1) for A in standard(2,n)),key=lambda A:A); st=sorted(set(st))
        im={};bad={}
        for A in sorted(st,key=lambda A:(len(A),A)):
            t=build(A,kind)
            if t is None: bad.setdefault('no tape',A); continue
            if not B.is_blp(t): bad.setdefault('not valid',(A,t)); continue
            u=member(t,top)
            if not u: bad.setdefault('not reached from C8' if u is False else 'membership undecided',A); im[A]=t; continue
            im[A]=t
        ks=[A for A in st if A in im]; cnt=[0,0,0]; first={}
        for i in range(len(ks)-1):
            v=cmp(im[ks[i]],im[ks[i+1]])
            a,b=norm(im[ks[i]])[0],norm(im[ks[i+1]])[0]
            if v==-1 and a==b: v='equal rank'
            if v==-1: cnt[0]+=1
            else:
                cnt[1]+=1
                key=(max(len(ks[i]),len(ks[i+1])),len(ks[i])+len(ks[i+1]))
                if v not in first or key<first[v][0]: first[v]=(key,ks[i],ks[i+1])
        print('==',kind,'matrices',len(st),'images',len(ks),'neighbours increasing',cnt[0],'not',cnt[1])
        for a,b in bad.items(): print('  first',a,':',(ms(b[0])+' -> '+sh(b[1])) if a=='not valid' else ms(b))
        for v,(k,a,b) in first.items(): print('  smallest with',v,':',ms(a),'<',ms(b),' -> ',sh(im[a]),' | ',sh(im[b]))
