import re
from law import parse
def rd(f):
    r=[]
    for l in open(f):
        if l.startswith('=='):r.append('?')
        elif l.startswith('rank:'):
            v=l[5:].split('   (')[0].strip()
            if re.fullmatch(r'[w0-9^()+* ]+',v):r[-1]=v
    return [r[i:i+3] for i in range(0,len(r),3) if '?' not in r[i:i+3]]
def note(x):
    if not x:return 'z'
    k=1
    while k<len(x) and x[k]==x[0]:k+=1
    return '(o %s %d %s)'%(note(x[0]),k,note(x[k:]))
T={tuple(t) for f in('batch-a.out','batch-b.out') for t in rd(f)}
T=sorted(T,key=lambda t:(len(t[0]),t))
print('''import OpsNoteLaw
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
def z : ONote := .zero
def o (a : ONote) (k : Nat) (b : ONote) : ONote := .oadd a k.toPNat' b
def ok (x a b : ONote) : Bool := match x.fundamentalSequence with
  | .inr f => f (1+shift x) == a && f (3+shift x) == b
  | _ => false''')
for i in range(0,len(T),40):
    print('def L%d : List (ONote × ONote × ONote) := [%s]'%(i//40,',\n '.join('(%s,%s,%s)'%tuple(note(parse(s)) for s in t) for t in T[i:i+40])))
m=(len(T)+39)//40
print('def all := '+' ++ '.join('L%d'%i for i in range(m)))
print('#eval (all.length, (all.filter fun t => ok t.1 t.2.1 t.2.2).length, (all.filter fun t => shift t.1 = 1).length)')
