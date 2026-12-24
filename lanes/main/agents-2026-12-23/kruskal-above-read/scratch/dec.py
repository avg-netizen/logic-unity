# dec.py: writes Dec.lean: the library's parser (decode, epsilon step) against the parser of paper-read, and the row bound
import sys,random
sys.path.insert(0,'../../paper-read/scratch'); from defs import *
src=open('rows.py').read(); exec(src[src.index('rnd='):src.index('def good')])
L=[]
while len(L)<25:
    p=rp(rnd.randint(1,3))
    if not legal(p): continue
    U=Stem+RR(0,p)
    if len(U)<=60 and U not in L: L.append(U)
X=list(L)
for U in L*3:
    V=[[list(x),m] for x,m in U]; i=rnd.randrange(3,len(V)); r=rnd.randrange(3)
    if r==0: V[i][0][rnd.randrange(len(V[i][0]))]+=rnd.choice([-1,1])
    elif r==1: V=V[:i]
    else: V.insert(i,[list(V[i][0]),V[i][1]])
    if all(e>=0 for x,m in V for e in x): X.append(tuple((tuple(x),m) for x,m in V))
b=[parse(U) is not None for U in X]
print(len(X),'tapes, accepted by the paper parser',sum(b))
f=lambda U:'['+','.join('([%s],%d)'%(','.join(map(str,x)),m) for x,m in U)+']'
open('Dec.lean','w').write('''import LogicUnity.CrossRepo.PointerCoverParseTape
import LogicUnity.CrossRepo.BOPathIndexSubstitution
open LogicUnity.CrossRepo LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse

def rd (s : String) : List (List (List ℕ × ℕ) × Bool) := (s.splitOn "\\n").filter (· ≠ "") |>.map fun l =>
  let ps := l.splitOn "|"
  ((ps.drop 1).map fun r => let n := (r.splitOn " ").map (·.toNat!); (n.drop 1, n.head!), ps.head! == "1")
#eval show IO Unit from do
  let D : List (List (List ℕ × ℕ) × Bool) := rd (← IO.FS.readFile "dec.txt")
  let ok := D.filter fun (U, b) => (decode (BOPath.Above.Product.epsStep 5) U).isSome == b
  let acc := D.filter fun (U, _) => (decode (BOPath.Above.Product.epsStep 5) U).isSome
  let bd := acc.filter fun (U, _) => (U.drop 3).zipIdx.all fun ((x, m), n) => x.length ≤ 6 && m ≤ 3 && x.all (· ≤ n + 5)
  IO.println s!"{D.length} tapes, same answer {ok.length}, accepted {acc.length}, of these within the bound {bd.length}"
''')
open('dec.txt','w').write('\n'.join('|'.join([str(int(t))]+[' '.join(map(str,(m,)+x)) for x,m in U]) for U,t in zip(X,b)))
