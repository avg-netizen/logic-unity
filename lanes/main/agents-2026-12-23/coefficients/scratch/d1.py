import re
from law import parse,Z,ONE,tower
from collections import Counter
def rd(f):
    out=[];r=None
    for l in open(f):
        if l.startswith('=='):t=l[3:].strip()
        elif l.startswith('rank:'):
            v=l[5:].split('   (')[0].strip()
            if re.fullmatch(r'[w0-9^()+* ]+',v):out.append((t.count('/'),parse(v),v,t))
    return out
def T(m):
    x=Z
    for _ in range(m):x=(x,)
    return x
def cmp_sub(e,t):   # s with t+s=e
    if not t:return e
    # t=(p,) one power
    if e[0]==t[0]:return e[1:]
    return e
def ln(t):return sum(cost(e) for e in t)
def cost(e):
    m=0
    while T(m+1)<=e:m+=1
    return m+1+ln(cmp_sub(e,T(m)))
def rows(x):return 2+sum(1+ln(e) for e in x)
def ht(x):return 0 if not x else 1+ht(x[0])
def coef(x):
    if not x:return 0
    return max(max(Counter(x).values()),max(coef(e) for e in x))
D={}
for f in('batch-a.out','batch-b.out'):
    for d in rd(f):D[d[3]]=d
D=list(D.values());print(len(D),len({d[1] for d in D}))
print('rows-min',Counter(d[0]-rows(d[1]) for d in D))
print('coef slack',min(d[0]-coef(d[1]) for d in D),'ht slack',min(d[0]-ht(d[1]) for d in D), 'sum',min(d[0]-ht(d[1])-coef(d[1]) for d in D))
print('formula: rows-coef',min(rows(d[1])-coef(d[1]) for d in D),'rows-ht',min(rows(d[1])-ht(d[1]) for d in D))
for d in D:
    if d[0]!=rows(d[1]):print(d[0],rows(d[1]),d[2],d[3]);break
import sys
if len(sys.argv)>1:
    def note(x):
        if not x:return 'z'
        k=1
        while k<len(x) and x[k]==x[0]:k+=1
        return '(o %s %d %s)'%(note(x[0]),k,note(x[k:]))
    S=sorted({(d[0],d[1]) for d in D},key=lambda t:(t[0],len(str(t[1])),t[1]))
    with open(sys.argv[1],'w') as f:
        print('''import OpsCoef
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
def z : ONote := .zero
def o (a : ONote) (k : Nat) (b : ONote) : ONote := .oadd a k.toPNat' b''',file=f)
        for i in range(0,len(S),40):
            print('def L%d : List (Nat × ONote) := [%s]'%(i//40,',\n '.join('(%d,%s)'%(n,note(x)) for n,x in S[i:i+40])),file=f)
        print('def all := '+' ++ '.join('L%d'%i for i in range((len(S)+39)//40)),file=f)
        print('''-- pairs; rows ≥ leastN; rows = leastN; the three bounds; equality in the coefficient, height, sum bound
#eval (all.length, all.countP fun t => leastN t.2 ≤ t.1, all.countP fun t => leastN t.2 = t.1,
  all.countP fun t => mc t.2+2 ≤ t.1 ∧ hgt t.2+2 ≤ t.1 ∧ mc t.2+hgt t.2+1 ≤ t.1 ∧ terms t.2+2 ≤ t.1,
  all.countP fun t => mc t.2+2 = t.1, all.countP fun t => hgt t.2+2 = t.1, all.countP fun t => mc t.2+hgt t.2+1 = t.1)''',file=f)
