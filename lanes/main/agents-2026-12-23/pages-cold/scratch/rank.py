# The rank rules of lanes/main/mixed/EXPOSITION.md, section 1, programmed from its words.
import sys
sys.path.insert(0,sys.argv[1])
def step(n): return (n-1)//2 if n%2 else 1 if n==4 else None
def valid(P):
    if len(P)<2 or P[0][0]!=(0,1,2) or P[1][0]!=(0,1,2,3): return False
    for i,(x,l) in enumerate(P,1):
        n=len(x)
        if n<3 or any(a>=b for a,b in zip(x,x[1:])) or x[-2:]!=(i,i+1): return False
        if not(n==2*l+1 or n==4 and l==1 or n%2==0 and n>4 and l in(n//2,n//2-1)): return False
    return True
def tape(s,steps={}):
    P=[]
    for i,r in enumerate(s,1): P.append((tuple(r),steps.get(i) or step(len(r))))
    assert valid(P),P; return P
def copy(P):
    if len(P)==2: return None
    t,l=P[-1]; a=t[-(l+2)]; b=t[-(l+1)]; d=t[-2]
    if a==0: return None
    Q=P[:-1]
    for r in range(a,b):
        x,m=P[r-1]; y=[]
        for e in x:
            if e>=a: y.append(e+d-a)
            elif e<t[0]: y.append(e)
            elif e in t: y.append(t[t.index(e)+l])
            else: return None
        Q.append((tuple(y),m))
    return Q
def complete(P,i):
    x,_=P[i-1]; l=(len(x)-1)//2; p=x[l-1]; M=x[l:-2]; A=x[:l]; T=[]; z=x[l]
    while True:
        z=P[z-1][0][-3]
        if z<=p: break
        T.append(z)
    T.sort(); u=len(T)
    if u==0: return P
    new=[(A+tuple(T[:r])+M+tuple(range(i,i+r+1)),l+r) for r in range(1,u+1)]+[(A+tuple(T)+M+tuple(range(i,i+u+2)),l+u)]
    return P[:i-1]+new+[(tuple(e+u if e>i else e for e in y),m) for y,m in P[i:]]
def allc(P):
    n=len(P)
    for i in range(n,0,-1):
        if len(P[i-1][0])%2 and len(P[i-1][0])>3: P=complete(P,i)
    return P
def lim(P,m):
    a=P[-1][0][3]; Q=P[:-1]
    for _ in range(m):
        n=len(Q); R=copy(Q+[((a,n+1,n+2),1)]); assert R is not None; Q=R
    return Q
def rule(P):
    t,l=P[-1]
    if len(P)==2: return 1,None
    c=copy(P)
    if c is None: return 2,P[:-1]
    if t[:3]==(0,1,2) and len(t)==5: return 3,P[:-1]
    if t[:3]==(0,1,2) and len(t)==6 and l==3: return 4,None
    Q=allc(c); assert valid(Q),Q; return 5,Q
def rank(P,fuel=10000):   # finite ranks only
    k=0
    while True:
        r,Q=rule(P)
        if r==1: return k
        if r==4: return 'limit'
        k+=r==3; P=Q
S3=[(0,1,2),(0,1,2,3),(0,1,2,3,4)]; f=lambda P:' '.join('(%s)/%d'%(','.join(map(str,x)),l) for x,l in P)
if __name__=='__main__':
    print('two rows',rank(tape(S3[:2])),' stem',rank(tape(S3)))
    P=tape(S3+[(0,1,2,3,4,5)],{4:3}); print('P rule',rule(P)[0])
    for m in range(0,7): Q=lim(P,m); assert valid(Q); print(' m',m,'rows',len(Q),'rank',rank(Q),f(Q[3:]) if m<4 else '')
    A=tape([(0,1,2),(0,1,2,3),(0,3,4)]); print('rule 2:',rule(A)[0],rank(A))
    A=tape(S3+[(1,3,4,5)]); print('rule 2:',rule(A)[0],rank(A))
    A=tape(S3+[(2,3,4,5)]); print('rule 5:',rule(A)[0],'copy',f(copy(A)[3:]),'result',f(rule(A)[1][3:]))
    # figures of Qi's paper (sources/, lines 748-923)
    A=tape(S3+[(3,4,5)]); print('Qi copy 1',f(copy(A)[3:]))
    B=S3+[(0,1,2,3,4,5)]; q=lambda P:[x for x,l in P]
    A=copy(tape(B+[(2,3,5,6)],{4:2})); assert A==tape(B+[(0,1,3,5,6),(0,1,3,5,6,7)],{4:2,6:2}); assert copy(A) is None
    C=complete(A,5); assert C==tape(B+[(0,1,2,3,5,6),(0,1,2,3,5,6,7),(0,1,3,5,7,8)],{4:2,5:3,7:2}),C; print('Qi, two copies and one completion: agree')
    # rows with 7 entries and more: follow the rules from many tapes, every tape on the way must be valid
    import random; r=random.Random(2); seen=odd=0
    from defs import prt,M as Mv,S as sd,R as Ra
    for w in [sd,Ra(sd),Mv(sd,sd,[],[]),Mv(sd,sd,[sd],[0])]:
        for _ in range(60):
            P=list(prt(w))[:r.randint(4,60)]
            for _ in range(80):
                k,Q=rule(P); 
                if k==1 or len(P)>400: break
                seen+=1; odd+=k==5 and any(len(x)>=7 and len(x)%2 for x,l in Q)
                P=lim(P,r.randint(1,2)) if k==4 else Q
                assert valid(P)
    print('tapes on the way',seen,'with a long odd row after rule 5',odd,'all valid')
    from defs import *
    import re
    page=open(sys.argv[2]).read()
    def rows(txt): return [(tuple(map(int,x.split(','))),int(l) if l else step(x.count(',')+1)) for x,l in re.findall(r'\(([\d,]+)\)(?:/(\d))?',txt)]
    s='seed'; blocks=re.findall(r'(?:^    \(.*\n?)+',page,re.M); b=[rows(x) for x in blocks]
    print('blocks',[len(x) for x in b])
    st=lambda p:list(prt(p)); seed=b[0]; assert seed==st(s); print('seed: 8 rows agree')
    print('base step',b[1:2] and blocks[1].strip())
    U=st(M(s,s,[],[])); assert U==seed+b[2] and valid(U); print('move s s () ():',len(U),'rows agree, valid')
    V=st(M(s,s,[s],[0])); assert V==U+b[3] and valid(V); print('word 0:',len(V),'rows agree')
    W=st(M(s,s,[s],[0,1])); assert W==V+rows('(0,1,2,25,46,47)/3'); print('word 01:',len(W),'rows agree')
    x=(1,S,S,())
    for w in ['','0','00','01','010','011','012']: print('  word',w or '()','sum in x (exponents of omega):',[(e) for o,e in sm(['x'],read(1,[int(c) for c in w]))] if len(w)<2 or True and w in('0','01','011','012') else 'see below')
