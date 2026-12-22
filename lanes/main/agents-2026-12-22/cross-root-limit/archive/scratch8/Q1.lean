import LogicUnity.CrossRepo.RoadCrossRootLimitLetter
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Product
open RawBLPWellFormed RawCallOrder RawLiteralReach
def B0 : Pat := pb epsStep 0
/-- add a tape and its prefixes of at least 4 rows -/
def addAll (len : ℕ) (acc : Std.HashSet Pat × List Pat) (Q : Pat) : Std.HashSet Pat × List Pat :=
  (List.range (Q.length - 3)).foldl (fun acc k =>
    let X := Q.take (Q.length - k)
    if X.length ≤ len && !(acc.1.contains X) then (acc.1.insert X, X :: acc.2) else acc) acc
def grow (w len : ℕ) (seen : Std.HashSet Pat) (front : List Pat) : Std.HashSet Pat × List Pat :=
  front.foldl (fun acc P =>
    (List.range w).foldl (fun acc i =>
      match rawStep P i with
      | some Q => if Q.length ≤ len then addAll len acc Q else acc
      | none => acc) acc) (seen, [])
def search (w len : ℕ) : ℕ → Std.HashSet Pat → List Pat → Std.HashSet Pat
  | 0, seen, _ => seen
  | d+1, seen, front => let r := grow w len seen front; search w len d r.1 r.2
def coneOf (P : Pat) (w len d : ℕ) : Std.HashSet Pat :=
  let s := addAll len (({} : Std.HashSet Pat), []) P
  search w len d s.1 s.2
def hasPre (c : Std.HashSet Pat) (X : Pat) (extra : ℕ) : Bool :=
  c.toList.any (fun Y => X.isPrefixOf Y && X.length + extra ≤ Y.length)
-- cone below the reading base pb 0
def c0 := coneOf (stem ++ pb epsStep 0) 3 90 10
#eval c0.size
-- controls: known in place below pb 0
#eval (c0.contains (stem ++ (factorRows ++ [nodeRow 3 (slot factorRows)])), c0.contains (stem ++ [nodeRow 3 4]))
-- (a) omegaLetter 1 followed by a row
#eval (hasPre c0 (stem ++ omegaLetter 1) 1, hasPre c0 (stem ++ omegaLetter 1) 0, hasPre c0 (stem ++ omegaLetter 2) 0)
-- cone below pb 1
def c1 := coneOf (stem ++ pb epsStep 1) 3 90 10
#eval c1.size
-- controls: known in place below pb 1
#eval (c1.contains (stem ++ seqB epsStep factorRows 0 1), c1.contains (stem ++ Src.im4 epsStep (.mv .seed .seed)), c1.contains (twinT factorRows factorRows 0))
-- (a) again, (b) the step at the raised position, (c) the index twin
#eval (hasPre c1 (stem ++ omegaLetter 1) 1, hasPre c1 (stem ++ omegaLetter 2) 0)
#eval c1.contains (stem ++ (B0 ++ Product.attach (extendBy [] (atBlock factorRows)) epsStep (slot B0)))
#eval c1.contains (stem ++ (B0 ++ Product.placed (inscribe (atBlock factorRows) factorRows epsStep) (factorRows ++ [nodeRow 3 (slot factorRows)]) (slot B0)))
#eval c1.contains (stem ++ (B0 ++ Product.placed (inscribe (atBlock factorRows) factorRows epsStep) (omegaLetter 1) (slot B0)))
end LogicUnity.CrossRepo.RoadCrossRoot.Calc
