"""paths from D for the outside program, and my values: ref.lean prints theirs"""
import random; from iblp import *
rng=random.Random(4); paths=[];vals=[]
def op(X,n):
    if n==0 or piv(X[-1])==0: return X[:-1]
    if n==1: return expandX(X,1)[:len(X)]
    return expandX(X,n-1)
while len(paths)<60:
    X=rd(DD); p=[]
    for _ in range(rng.randint(1,12)):
        n=rng.choice((0,1,1,2,2,3)); Y=op(X,n)
        if len(Y)>70 or len(Y)<4: break
        X=Y;p.append(n)
    if p: paths.append(p); vals.append(X)
open('mine.txt','w').write('\n'.join(shX(X) for X in vals)+'\n')
with open('Ev.lean','w') as h:
    h.write('import IBLP030\nopen IBLP\ndef sh (r : Line) : String := s!"{r.period}[" ++ ",".intercalate (r.pts.map fun x => toString x ++ (if r.marks.contains x then "*" else "")) ++ "]"\n')
    h.write('def paths : List (List Nat) := ['+','.join(map(str,paths))+']\n#eval IO.println ("\\n".intercalate (paths.map fun p => " ".intercalate ((p.foldl op IBLP.D).map sh)))\n')
