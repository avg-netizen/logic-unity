"""cover5.py K: which valid tapes with at most 5 rows are covered (with ladders, HAND.md section 5) by ANY diagram with at most K rows reached from D, not only those reached from D themselves.
Diagrams: dump of deep.cpp.  T must also satisfy (Full): no old row of T is left to complete.  Hits are then followed through random calls (ladder.py) as a check."""
import sys,os,itertools,collections,random,io,contextlib,re
A=os.path.dirname(os.path.abspath(__file__))+'/../..'
sys.path.insert(0,A+'/iblp-trial/scratch'); os.chdir(A)
from inv import *; import ladder as LD
K=int(sys.argv[1]); 
Xs=[]
for line in open(os.path.expanduser('~/.cache/logic-unity-scratch/C/dg%d'%K)):
    X=[]
    for w in line.split():
        l,b=w[:-1].split('['); pts=[(int(x.rstrip('*')),x.endswith('*')) for x in b.split(',')]
        X.append((int(l),tuple(x for x,_ in pts),frozenset(x for x,m in pts if m)))
    Xs.append(tuple(X))
Xs.sort(key=len)
# valid tapes with <=5 rows, as in allsmall.py
Z=[B.ZERO]; lev={2:Z}
for i in (3,4,5):
    Z=[(t[0]+(p+(i,i+1),),t[1]+(l,)) for t in Z for k in range(1,i+1) for p in itertools.combinations(range(i),k) for l in ([(k+2)//2] if k%2 else ([1] if k==2 else [(k+2)//2-1,(k+2)//2]))]; lev[i]=Z
def ok(t): return all(B.is_blp(t) for _ in (0,))
allT=[t for i in lev for t in lev[i] if B.is_blp(t)]
def full(t):
    for s,l in zip(*t):
        a=s[:-1]
        if l>=2 and len(a)==2*l:
            u=a[-l]; w=t[0][u-1][:-1]
            if (w[-2] if len(w)>1 else 0)>a[-l-1]: return False
    return True
NAMES={}
if len(sys.argv)>2:                       # named tapes in place of all small ones
    NAMES={'p_start':B.P_START,'p_init':B.P_INIT,'fig17':B.P_FIG17,'p_BO':B.P_BO,'C8':C8,'p_omega':B.P_OMEGA,'p_prime':B.P_PRIME,'eps0 figure':B.P_EPS0_FIG,'p_EP':B.P_EP,'P':(DD[0][:5],DD[1][:5]),'D':DD}
    allT=list(NAMES.values())
children=collections.defaultdict(set); goal=set()
for t in allT:
    if not full(t): continue
    goal.add(t)
    rows=tuple(zip(t[1],(s[:-1] for s in t[0])))
    for i in range(len(rows)): children[rows[:i]].add(rows[i])
print('valid tapes',len(allT),'without a row left to complete',len(goal))
def way(X,x,cache):
    if x not in cache:
        s={x}; y=x
        while y>0: y=X[y-1][1][-2] if len(X[y-1][1])>1 else 0; s.add(y)
        cache[x]=s
    return cache[x]
S={}            # diagram -> list of (T-prefix, phi, last row used)
allst={():[((),(0,),0)]}
hit={}
for X in Xs:
    N=len(X); prev=allst.get(X[:-1])
    if prev is None: continue
    wc={}; new=[]; W=set()
    def lad(R,a,l,ph):
        """ladders of the medium row (l,a) starting at R; does one end exactly at N?"""
        e=ph(a[-l-1]); goal_=ph(a[-l]); k=len(a)-l
        def rec(R,e,out):
            L,A_,M=X[R-1]
            if len(A_)<=L or A_[-L-1]!=e or A_[0]!=ph(a[0]): return False
            F={A_[i]:A_[i+L] for i in range(len(A_)-L)}
            if any(F.get(ph(a[i]))!=ph(a[i+l]) for i in range(k-1)): return False
            o=out+[(e,R)]
            if any(F.get(x)!=y for x,y in o) or any(y not in M for x,y in out): return False
            if A_[-L]==goal_: return len(A_)==2*L and R==N
            if len(A_)>=2*L: return False
            return any(rec(c,A_[-L],o) for c in range(R+1,N+1))
        return rec(R,e,[])
    for (tp,phi,end) in prev:
        for (l,a) in children.get(tp,()):
            k=len(tp)+1
            for R in (range(max(end+1,k),N+1) if len(a)==2*l and l>=2 else (N,) if N>end else ()):
                if k==1 and R!=1: continue
                L,A_,M=X[R-1]; f=phi+(R,)
                if A_[0]!=f[a[0]]: continue
                F={A_[i]:A_[i+L] for i in range(len(A_)-L)}
                if any(F.get(f[a[i]])!=f[a[i+l]] for i in range(len(a)-l)): continue
                if len(a)>1 and f[a[-2]] not in way(X,R,wc): continue
                if len(a)==2*l and l>=2 and not lad(R,a,l,lambda v:f[v]): continue
                st=(tp+((l,a),),f,N)
                if st in W: continue
                W.add(st); new.append(st)
                t=(tuple(a+(i+2,) for i,(l,a) in enumerate(st[0])),tuple(l for l,a in st[0]))
                if t in goal and t not in hit: hit[t]=(X,f)
    allst[X]=prev+new
    if N==K: del allst[X]
if NAMES:
    for n,t in NAMES.items(): print(n,len(t[0]),'rows; full' if full(t) else 'rows; NOT full',':','covered, diagram with %d rows'%len(hit[t][0]) if t in hit else 'not covered')
    sys.exit()
print('diagrams',len(Xs),'covered tapes by rows',sorted(collections.Counter(len(t[0]) for t in hit).items()))
sys.argv=['x']; buf=io.StringIO()
with contextlib.redirect_stdout(buf): exec(open('zfc-review/scratch/small5.py').read().split("d=[k for k in op if k in tab]")[0],globals())
opn={(tuple(r for r,_ in k),tuple(s for _,s in k)) for k in op}
new=[t for t in hit if t in opn]
print('open five-row tapes in the list of zfc-review:',len(opn),' covered now:',len(new))
F=lambda t:''.join('('+','.join(map(str,r))+')/'+str(s) for r,s in zip(*t))
reach=[t for t in hit if len(t[0])==5 and t[0][2:3]!=((0,1,2,3,4),)]
print('covered with row 3 not (0,1,2,3,4):',len(reach))
for t in sorted(new): print('NEW',F(t),' by ',shX(hit[t][0]),' phi',hit[t][1])
# follow the hits through calls
rng=random.Random(1); res=collections.Counter()
for t in sorted(hit):
    if len(t[0])<4: continue
    X,f=hit[t]; n=len(t[0]); X=tuple((l,a,tuple(sorted(m))) for l,a,m in X)
    for rep in range(3):
        P=Pair(t,X,{**{i:f[i+1]-1 for i in range(1,n)},n:len(X)}); b=LD.check3(P)
        if b: res['start does not check: '+str(b[0][0])]+=1; break
        for s in range(25):
            c=B.case(P.t)
            if c=='zero': res['end']+=1; break
            m=1 if c!='limit' else rng.choice((0,1,1,2))
            if len(tcall(P.t,m)[0][0])>60: res['long']+=1; break
            Q,why=LD.answer3(P,m); b=LD.check3(Q) if Q else [why]
            if b: res['FAIL '+str(b[0])]+=1; print('FAIL',F(t),b[0]); break
            P=Q
        else: res['25 calls']+=1
print('followed',dict(res))
w=lambda t:max(map(len,t[0]))
print('new by width',sorted(collections.Counter(map(w,new)).items()),' open by width',sorted(collections.Counter(map(w,opn)).items()))
rest=sorted((t for t in opn if t not in hit),key=lambda t:(sum(map(len,t[0])),t))
print('smallest open tapes not covered:'); [print('   ',sum(map(len,t[0])),F(t),'' if full(t) else 'has a row left to complete') for t in rest[:6]]
print('not covered',len(rest),'of them with a row left to complete',sum(not full(t) for t in rest))
s4=[t for t in lev[4] if B.is_blp(t) and t not in hit]
print('four-row tapes not covered',len(s4),'of',sum(B.is_blp(t) for t in lev[4]),'; with a row left',sum(not full(t) for t in s4))
