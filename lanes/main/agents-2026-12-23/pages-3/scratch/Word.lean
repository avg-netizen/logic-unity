import LogicUnity.CrossRepo.RoadCrossRootPlainRank
import LogicUnity.CrossRepo.RoadFiniteProofAudOrder
import LogicUnity.CrossRepo.PointerCoverMixed
open LogicUnity.CrossRepo LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.BOPath.Above LogicUnity.CrossRepo.BOPath.Above.Product
namespace Ex
open RoadCrossRoot.Plain
#print LogicUnity.CrossRepo.RawPointerWords.blocks
#print LogicUnity.CrossRepo.RawPointerWords.Allowed
#check @amount_atom
#check @amount_copy
#print Mixed.legal
open Words in
#print lower
def sr (r : List ℕ × ℕ) : String := "(" ++ ",".intercalate (r.1.map toString) ++ ")/" ++ toString r.2
def st (P : List (List ℕ × ℕ)) : String := " ".intercalate (P.map sr)
/-- increasing lists ending in i, i+1 with at least three entries -/
def subs : List ℕ → List (List ℕ)
  | [] => [[]]
  | x :: t => (subs t) ++ (subs t).map (x :: ·)
def rowsAt (i : ℕ) : List (List ℕ × ℕ) :=
  ((subs (List.range i)).filter (· ≠ [])).flatMap fun a =>
    let r := a ++ [i,i+1]; let n := r.length
    if n % 2 = 1 then [(r,(n-1)/2)] else if n = 4 then [(r,1)] else [(r,n/2),(r,n/2-1)]
#eval show IO Unit from do
  for r in rowsAt 3 do
    let P := two ++ [r]
    IO.println s!"{rule P}: {st P}"
#eval show IO Unit from do
  for r in rowsAt 3 do
    for q in rowsAt 4 do
    let P := two ++ [r,q]
    if rule P = 2 ∧ (q.1.getD (q.1.length - q.2 - 2) 0) ≠ 0 then IO.println s!"{rule P}: {st P}"
def mv (p q : Mixed) (ks : List Mixed) (w : List ℕ) : Mixed := .move p q ks.length (fun i => ks[i]) w
#eval show IO Unit from do
  for p in [mv .seed .seed [.seed] [0], mv .seed .seed [.seed] [0,1]] do
    let U := p.tape epsStep
    IO.println s!"{U.length} rows, ok {Mixed.ok p}, canonical {decide (Mixed.Normal.standard (epsStep 5) U)}: {st U}"
end Ex
namespace Ex
open RoadCrossRoot.Plain
def S0 : Tape := two ++ [([0,1,2,3,4],2)]
#eval (rule (two ++ [([0,3,4],1)]), rule (S0 ++ [([1,3,4,5],1)]), (copy (two ++ [([0,3,4],1)])).isSome, (copy (S0 ++ [([1,3,4,5],1)])).isSome)
end Ex
