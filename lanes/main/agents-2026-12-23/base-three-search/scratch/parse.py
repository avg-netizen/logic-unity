# parse.py: the parser of paper-read over concrete bases whose first row does not begin with 3: does it accept each tape, and is what it returns always a source with exactly this tape (also for tapes with one change)?
import sys,random
sys.path.insert(0,'../../paper-read/scratch'); import defs; from defs import *
s=open('same.py').read(); exec(s[s.index('rnd='):s.index('def term')])
ns=defs.__dict__; full=open('../../paper-read/scratch/defs.py').read(); a=full.index('def T(k,j)'); src=full[a:full.index('def L(k,P,Q,j)')].replace('up(5,mon(j,5),(((3,4,5,6),1),node(5,6)))','T0(j)')
def rp(d):
    r=rnd.random()
    if d==0 or r<.3: return S
    if r<.45: return R(rp(d-1))
    K=[rp(d-1) for _ in range(rnd.choice([0,1,1,2]))]; n=rnd.randint(0,4)
    return M(rp(d-1),rp(d-1),K,[rnd.randint(0,len(K)+k-1) if len(K)+k else 0 for k in range(n)])
# the last three: rows that look like links or like the row (0,1,2,3,..)
nd=lambda a,b:((0,1,2,a,b,b+1),3)
fix=[[nd(5,5)],[nd(3,5)],[nd(3,5),nd(3,6)],[nd(5,5),nd(5,6),nd(6,7)],[nd(3,5),nd(5,6),nd(6,7),((3,4,5,6,7),2)]]
n=acc=ch=0
for z in range(int(sys.argv[1])):
    m=rnd.randint(1,5); T0=base(m,z%2==0)
    if z<len(fix): T0=lambda j,B=tuple(fix[z]):up(5,mon(j,5),B); m=len(fix[z])
    ns['T0']=T0; exec(src.replace('len(T(k,5))+19',''),ns); ns['T']=memo(ns['T'])
    for f in ('RR','D'): ns[f].cache_clear()
    prs=lambda P:defs.D(len(P),0,P); L_=[]
    while len(L_)<40:
        p=rp(rnd.randint(1,3)); P=defs.RR(0,p)
        if legal(p) and len(P)<=75 and P not in L_: L_.append(P)
    for P in L_:
        q=prs(P); assert q is not None and legal(q) and defs.RR(0,q)==P,(z,p); n+=1
        for _ in range(8):
            V=[[list(x),k] for x,k in P]; i=rnd.randrange(len(V)); r=rnd.randrange(4)
            if r==0 and V[i][0]: V[i][0][rnd.randrange(len(V[i][0]))]+=1
            elif r==1: V=V[:i]
            elif r==2: V.insert(i,[list(V[i][0]),V[i][1]])
            else: V.append([list(nd(len(V)+4-rnd.randint(0,9),len(V)+4)[0]),3])
            V=tuple((tuple(x),k) for x,k in V); ch+=1; q=prs(V)
            if q is not None: acc+=1; assert legal(q) and defs.RR(0,q)==V,(z,V)
print('tapes',n,'all accepted with a source of exactly this tape; changed tapes',ch,'accepted',acc,', each with a source of exactly this tape')
