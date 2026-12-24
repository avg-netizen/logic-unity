# same.py: the rows of coll.cpp with concrete bases (first row not beginning with 3) against the rows of paper-read/defs.py with T replaced; also: collisions among concrete bases
import sys,random,subprocess,collections
sys.path.insert(0,'../../paper-read/scratch'); import defs; from defs import *
X=sys.argv[1]; rnd=random.Random(7)
def rowp(j):
    a=rnd.choice([(0,1,2),(0,),(1,2),(4,),(0,1,2,3),(0,1,2,4),(5,)])
    return (tuple(sorted(set(a+tuple(rnd.sample(range(3,j+9),rnd.randint(0,2)))))),rnd.randint(0,3))
def base(m,uniform):
    B=[rowp(5) for _ in range(m)]
    while B[0][0][0]==3: B[0]=rowp(5)
    memo={}
    def T(j):
        if uniform: return up(5,mon(j,5),tuple(B))
        if j not in memo:
            r=[rowp(j) for _ in range(m)]
            while r[0][0][0]==3: r[0]=rowp(j)
            memo[j]=tuple(r)
        return memo[j]
    return T
def term(tok):
    t=tok.pop(0)
    if t=='s': return S,99
    k=int(tok.pop(0)); p=term(tok); q=term(tok); assert tok.pop(0)=='['; K=[];ev=[]
    while tok[0]!=']':
        if tok[0][0]=='#': ev.append(int(tok.pop(0)[1:]))
        else: K.append(term(tok)); ev.append(None)
    tok.pop(0); assert tok.pop(0)==')'
    lift=lambda x:x[0] if x[0]==S else rr(x[0],x[1]-k)
    d=len(K);w=[];c=0
    for e in ev:
        if e is None: w.append(c);c+=1
        else: w.append(d+e)
    return M(lift(p),lift(q),[lift(x) for x in K],w),k
def rr(p,n):
    for _ in range(n): p=R(p)
    return p
tot=0
for m in range(1,7):
    out=subprocess.run([X,*sys.argv[2:5],str(m),str(m),'0','1'],capture_output=True,text=True).stdout.split('= ')[1:]
    for un in (True,False):
        T0=base(m,un); full=open('../../paper-read/scratch/defs.py').read(); a=full.index('def T(k,j)'); src=full[a:full.index('def L(k,P,Q,j)')]
        old='up(5,mon(j,5),(((3,4,5,6),1),node(5,6)))'; assert src.count(old)==1
        ns=defs.__dict__; ns['T0']=T0; exec(src.replace(old,'T0(j)'),ns); ns['T']=memo(ns['T']); defs.RR.cache_clear(); seen={}
        for o in out:
            l=o.strip().split('\n'); p,k=term([x for x in l[0].replace('(','( ').replace('[','[ ').replace(']',' ] ').replace(')',' ) ').split()])
            U=[]
            for r in l[1:]:
                if r[0]=='T':
                    h,f=r.split(':'); _,j,i=h.split(); f=[tuple(map(int,x.split('+'))) for x in f.split()]
                    g=lambda x:x+[s for a,s in f if a<=x][-1]
                    xs,mm=T0(int(j))[int(i)]; U.append((tuple(map(g,xs)),mm))
                else: xs=[int(x) for x in r.split()]; U.append((tuple(xs[:-1]),-xs[-1]-1))
            V=defs.RR(0 if p==S else k,p); assert legal(p); assert tuple(U)==V,(m,un,l[0]); tot+=1
            assert V not in seen,(m,un,seen[V],l[0]); seen[V]=l[0]
print('rows equal, no concrete collision:',tot,'tapes over',12,'bases')
