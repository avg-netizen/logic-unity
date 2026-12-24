import LogicUnity.CrossRepo.RoadCrossRootOpsReachEx
import LogicUnity.CrossRepo.RoadCrossRootOpsNames
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Count
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open LogicUnity.CrossRepo.RoadCrossRoot.Walk Joint Compose






def chain : ℕ → Pat → List Pat
 | 0, P => [P]
 | k+1, P => match childOf P with | none => [P] | some Q => P :: chain k Q








def W3 : Pat := [([0,1,2,3,4,5],3),([0,1,2,3,5,6],3),([0,1,2,3,6,7],3)]


def T0 := family epsStep 0
#eval T0
def tgt := (Comp.rdP (Calc.ready W3))
#eval tgt.isSome
def rd (P : Pat) : Option Wide.Tm := if P.take 3 = stem then (Comp.rdP (P.drop 3)) else none
/-- walks of bounded length and tape length -/
def go : ℕ → List (List Step × Pat) → List (List Step × Pat)
 | 0, l => l
 | k+1, l => l ++ go k (l.flatMap fun (s,P) =>
    (((List.range 2).map Step.call) ++ ((List.range P.length).filter (4 ≤ ·)).map Step.cut).filterMap fun x =>
      match cstep P x with | some Q => if Q.length ≤ 14 then some (s++[x],Q) else none | none => none)
/-- apply calls 0 while the case is M -/
def nf : ℕ → List Step × Pat → List Step × Pat
 | 0, x => x
 | k+1, (s,P) => if Raw.case P = .M then match rawStep P 0 with | some Q => nf k (s++[.call 0],Q) | none => (s,P) else (s,P)
def ste (x : List Step × Pat) (a : Step) : Option (List Step × Pat) := (cstep x.2 a).map fun Q => nf 9 (x.1++[a],Q)
def show' (x : List Step × Pat) := (x.1.map (fun | .call i => (0,i) | .cut k => (1,k)), x.2.length, x.2.drop 2, rd x.2 == tgt, (rd x.2).isSome)
#eval (cwalk T0 [.cut 6,.call 0,.call 0,.call 0,.call 0,.call 0], ((cwalk T0 [.cut 6,.call 0,.call 0,.call 0,.call 0,.call 0]).bind rd).map (fun t => reprStr t))
#eval show' (nf 9 ([],T0.take 6))
#eval show' (nf 9 ([],T0.take 7))
def e6 := (nf 9 ([.cut 6],T0.take 6))
def e7 := (nf 9 ([.cut 7],T0.take 7))
def nxt (l : List (List Step × Pat)) := l.flatMap fun x => (([.call 0,.call 1] : List Step) ++ ((List.range x.2.length).filter (3 ≤ ·)).map Step.cut).filterMap (ste x)
def cl (l : List (List Step × Pat)) := l.filter fun x => x.2.length ≤ 16
#eval (((cl (nxt (cl (nxt [e6,e7]))))++cl (nxt [e6,e7])).filter fun x => rd x.2 == tgt).map show'
#eval (((cl (nxt (cl (nxt (cl (nxt [e6,e7]))))))).filter fun x => rd x.2 == tgt).map show' |>.take 6
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Count
