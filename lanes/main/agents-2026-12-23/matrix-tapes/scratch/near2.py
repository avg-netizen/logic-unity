"""'near' with p0 = first row, node pointer = last row of an opening column, first row of a node column, tail 1.
1. neighbours in the matrix order with L columns; 2. N = P: a level-1 node (x,y,z,j) and the level-0 node (0,1,2,j) in its place have the same calls."""
import sys,random; sys.path.insert(0,'.')
from tp import *
import near
def build(A):
    par=parents(A); rows=[]; adr={}; ptr={}; lev={}; last={}; opn={}
    def add(*r): rows.append(r); return 3+len(rows)
    for i,(x,y) in enumerate(A):
        D=par[0][i]; R=par[1][i]; k=4+len(rows)
        if y==0:
            adr[i]=last[i]=add(0,1,2,3 if D<0 else adr[D],k,k+1); ptr[i]=3 if D<0 else adr[D]; continue
        E=D
        while E!=R and A[E][1]!=y: E=par[0][E]
        if E!=R:
            a,b,c=lev[i]=lev[E]; j=last[D] if opn.get(D) else adr[D]
            adr[i]=add(a,b,c,j,k,k+1); last[i]=add(a,b,c,k+1,k+2)
        else:
            xx,yy=(ptr[R],adr[R]) if A[R][1]==0 else (lev[R][2],last[R])
            adr[i]=add(xx,yy,k,k+1); lev[i]=(xx,yy,k); last[i]=add(xx,yy,k,k+1,k+2); opn[i]=1
    if any(a>=b for r in rows for a,b in zip(r,r[1:])): return None
    return T(*rows)
if __name__=='__main__':
    for L in (3,4,5):
        st=sorted({A for n in range(1,L+1) for A in standard(2,n)}); no,bad,re,im=near.test(st,build)
        print(L,len(st),'no tape',len(no),'neighbours not increasing by row chains',len(bad),[(v,ms(a),ms(b)) for _,_,v,a,b in sorted(bad,key=lambda x:x[:2])[:3]])
    A=((0,0),(1,1),(2,1),(3,0),(4,1)); Bm=((0,0),(1,1),(2,1),(3,1)); a,b=build(A),build(Bm)
    print(ms(A),'->',sh(a)); print(ms(Bm),'->',sh(b))
    P=lambda t,pos:(t[0][:pos]+((0,1,2)+t[0][pos][3:],)+t[0][pos+1:],t[1])
    pos=[i for i,r in enumerate(b[0]) if len(r)==6 and r[0]==3][-1]; b2=P(b,pos); print('with P7 for N7:',sh(b2))
    print('b2 is reached from the image of the first (strictly):',near.member(b2,a,3), b2!=a)
    # same calls: replace every (x,y,z,j,i,i+1)/3 coming from that row; compare after normalising all pure level-1 nodes
    def flat(t):
        rows=t[0]; out=[]
        for i,r in enumerate(rows):
            if len(r)==6 and r[:3]!=(0,1,2) and rows[r[1]-1][:3]==(0,1,2) and len(rows[r[1]-1])==6 and rows[r[1]-1][3]==r[0] and r[2]==r[1]+1: r=(0,1,2)+r[3:]
            out.append(r)
        return tuple(out),t[1]
    random.seed(1); n=0; fail=0; skip=0
    for _ in range(4000):
        x,y=b,b2
        for _ in range(40):
            if flat(x)!=flat(y): fail+=1; print('differ',sh(x)[:200],'|',sh(y)[:200]); break
            if len(x[0])>70: break
            m=random.choice((1,1,2)); cx,cy=B.case(x),B.case(y)
            if cx!=cy:
                if cx=='M' and cy=='limit': x=norm(x)[0]; skip+=1; continue
                fail+=1; print('case',cx,cy); break
            if cx=='zero': break
            x,y=call(x,m),call(y,m); n+=1
        if fail>3: break
    print('common calls',n,'extra M steps',skip,'failures',fail)
