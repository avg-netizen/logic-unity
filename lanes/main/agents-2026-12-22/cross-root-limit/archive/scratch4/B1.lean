import LogicUnity.CrossRepo.RoadCrossRootLimitTwin
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Product
open RawBLPWellFormed RawCallOrder RawLiteralReach
def B0 : Pat := pb epsStep 0
def rt : Pat := stem ++ (B0 ++ Product.attach (extendBy [] (atBlock factorRows)) epsStep (slot B0))
def shR : Pat := stem ++ closeAt B0 (Product.withReader (atBlock factorRows) epsStep (slot B0))
/-- bounded search of the cone: child indices below `w`, tapes of at most `len` rows -/
def grow (w len : ℕ) (seen : List Pat) (front : List Pat) : List Pat × List Pat :=
  front.foldl (fun (acc : List Pat × List Pat) P =>
    (List.range w).foldl (fun acc i =>
      match rawStep P i with
      | some Q => if Q.length ≤ len && !(acc.1.contains Q) then (Q :: acc.1, Q :: acc.2) else acc
      | none => acc) acc) (seen, [])
def search (w len : ℕ) : ℕ → List Pat → List Pat → List Pat
  | 0, seen, _ => seen
  | d+1, seen, front => let r := grow w len seen front; search w len d r.1 r.2
def cone : List Pat := search 3 150 12 [stem ++ pb epsStep 1] [stem ++ pb epsStep 1]
#eval cone.length
#eval (cone.any (fun X => rt.isPrefixOf X), cone.any (fun X => shR.isPrefixOf X), cone.contains rt, cone.contains shR)
#eval (cone.any (fun X => (stem ++ seqB epsStep factorRows 0 1).isPrefixOf X), cone.any (fun X => (stem ++ Src.im4 epsStep (.mv .seed .seed)).isPrefixOf X))
#eval (cone.map List.length).foldl max 0
end LogicUnity.CrossRepo.RoadCrossRoot.Calc
