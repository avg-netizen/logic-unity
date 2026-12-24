#!/usr/bin/env python3
"""extra.py: sources on which tidy has something to do (a raised move as second operand or as only kid), which the 130 sources of audit-mixed/scratch/sec2.py do not contain.
python3 extra.py gen -> Extra.lean (the library on these sources); ./chk.sh Extra; python3 extra.py cmp -> text program, clauses in the models, library compared."""
import sys,random,itertools
mode=sys.argv[1];sys.argv=['clauses.py']
import clauses as c
T=c.T;comp,tidy,canon,ecmp,prt,lean,H,tp=(T[k] for k in ('comp','tidy','canon','ecmp','prt','lean','H','tp'))
r=random.Random(5)
def up(n):   # sources with many raises
    if n<=0: return 's'
    if r.random()<.5: return ('r',up(n-1))
    d=r.choice([0,1,1,2]);w=tuple(r.randrange(d+k) for k in range(r.choice([1,1,2,3]))) if d else ()
    return ('m',up(n-2),up(n-1),tuple(up(n-1) for _ in range(d)),w)
def which(u):  # which branches of tidy occur in u
    if u==0: return set()
    i,a,b,s=u;out=which(a)|which(b)
    for o,_ in s:
        if o is not None: out|=which(o)
    w=(i,tidy(a),tidy(b),tuple((None if o is None else tidy(o),e) for o,e in s))
    return out|{'q' if ecmp(w,w[2])==0 else 'atom' if ecmp(w,T['hd'](w[3]))==0 else 'same'}
A=[];cnt={'q':0,'atom':0}
while len(A)<120:
    p=up(5);k=which(comp(p,0))
    if p in A or len(str(p))>260 or not k&{'q','atom'}: continue
    if 'atom' not in k and cnt['q']>=60: continue
    A.append(p)
    for x in k&{'q','atom'}: cnt[x]+=1
def answers():
    X=[comp(p,0) for p in A]
    yield 'cmp '+''.join('<=>'[ecmp(a,b)+1] for a in X for b in X)
    yield 'tidy '+''.join('<=>'[ecmp(tidy(a),b)+1]+('1' if tidy(a)==a else '0') for a in X for b in X)
    for i,p in enumerate(A): yield f'tape {i} {len(prt(p))} {H(tp(prt(p)))}'
if mode=='gen':
    t='''import LogicUnity.CrossRepo.RoadFiniteProofAudOrder
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath.Above.Product
/-! Written by `extra.py`: the library's comparator, tidy and canonical tapes on sources where tidy changes the expression. -/
def mv (p q : Mixed) (ks : List Mixed) (w : List ℕ) : Mixed := .move p q ks.length (fun i => ks[i]) w
'''
    for i in range(0,len(A),10): t+=f'def l{i} : List Mixed := [{", ".join(map(lean,A[i:i+10]))}]\n'
    t+='def all : Array Mixed := ('+' ++ '.join(f'l{i}' for i in range(0,len(A),10))+''').toArray
def tp (V : Pat) : String := " ".intercalate (V.map fun r => ".".intercalate (r.1.map toString) ++ "/" ++ toString r.2)
def H (s : String) : ℕ := (s.toList.foldl (fun (x : ℕ × ℕ) c => (x.1 + x.2 * c.toNat, x.2 + 1)) (0, 1)).1 % 1000003
mutual
  def ce : Expr → String
    | .seed => "s"
    | .move n p q c => s!"({n} {ce p} {ce q} {cs c})"
  def cs : Cnf → String
    | [] => "."
    | (none, _) :: c => "-" ++ cs c
    | (some a, _) :: c => ce a ++ "," ++ cs c
end
def o (r : Ordering) : String := match r with | .lt => "<" | .eq => "=" | .gt => ">"
#eval show IO Unit from do
  let e := all.map (Mixed.toExpr 0)
  let mut s := ""
  for a in e do for b in e do s := s ++ o (cmpExpr a b)
  IO.println ("cmp " ++ s)
  s := ""
  for a in e do
    let t := Mixed.Normal.tidy a
    let k := if ce t = ce a then "1" else "0"
    for b in e do s := s ++ o (cmpExpr t b) ++ k
  IO.println ("tidy " ++ s)
  for h : i in [0:all.size] do
    let V := Mixed.Normal.emitTape (epsStep 5) all[i]
    IO.println s!"tape {i} {V.length} {H (tp V)}"
#eval (all.all Mixed.ok, all.size)
'''
    open('Extra.lean','w').write(t);print('sources',len(A),cnt)
else:
    import re
    L=[l for l in open('Extra.log').read().split('\n') if re.match('cmp |tidy |tape ',l)];P=list(answers())
    print('text against library:',len(L),len(P),'lines; differences',sum(a!=b for a,b in zip(L,P)))
    C=[c.km(p) for p in A];U=[c.cp(0,x) for x in C];X=[comp(p,0) for p in A]
    print('sources',len(A),'branches',cnt,'; clauses of the models against text: cp',sum(c.ke(x)!=u for x,u in zip(X,U)),'tid',sum(c.ke(tidy(x))!=c.tid(u) for x,u in zip(X,U)),'(changed by tidy:',sum(tidy(x)!=x for x in X),') can',sum(c.km(canon(p))!=c.can(x) for p,x in zip(A,C)),'cE',sum(ecmp(x,y)!=c.cE(u,v) for x,u in zip(X,U) for y,v in zip(X,U)))
    q=P[0][4:];print('equivalent pairs of different sources',sum(q[i*len(A)+j]=='=' for i in range(len(A)) for j in range(i)))
