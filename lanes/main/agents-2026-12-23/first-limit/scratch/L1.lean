import LogicUnity.CrossRepo.RoadCrossRootOpsCountFive
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (unlayer)
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (childOf childOf_iff unLift unLift_lift)
open LogicUnity.CrossRepo.DotCrossRootJunkWord (Clear)
open Joint (JointInput)
open RawBLPWellFormed RawCompletionPrefix
open LogicUnity.CrossRepo.DotCrossRootJunkWord (noteFor noteFor_domain)
namespace Count
open Wide (OrdA)
variable {P Q U : Pat} {k n : ℕ}
def cs (P : Pat) : String := match Raw.case P with | .zero => "zero" | .del => "del" | .successor => "succ" | .M => "M" | .limit => "limit"
def sh' (P : Pat) : String := " ".intercalate (P.map fun r => String.join (r.1.map fun x => if x < 10 then toString x else s!"({x})") ++ (if r.2 = 1 then "" else s!"/{r.2}"))
partial def go (n : ℕ) (P : Pat) (acc : List Pat) : ℕ × List Pat := if n > 5000 then (n,P::acc) else if Raw.case P = Case.M then (match LogicUnity.TrackA.Raw.M P with | some Q => go (n+1) Q (P::acc) | none => (n,P::acc)) else (n,P::acc)
def eqD : Option Desc → Option Desc → Bool
  | some a, some b => cmpG a b == .eq
  | none, none => true
  | _, _ => false
def rd (s : String) : Pat := ((s.splitOn " ").filter (· ≠ "")).map fun w => match w.splitOn "/" with | [a,b] => ((a.splitOn ",").map (·.toNat!),b.toNat!) | _ => ([],0)
def _root_.main (_ : List String) : IO Unit := do
  let i ← IO.getStdin
  let s ← i.readToEnd
  let ts := (s.splitOn "\n").filter (· ≠ "") |>.map rd
  let mut res : List (Pat × Pat × Option Desc) := []
  for P in ts do
    let (n,l) := go 0 P []
    let Q := l.headD []
    res := res ++ [(P,Q,descT (P.drop 3))]
    IO.println s!"{P.length}->{Q.length} n={n} {cs Q} | {sh' (P.drop 3)} => {" => ".intercalate ((l.reverse.drop 1).map fun Q => sh' (Q.drop 3))}"
  for (P,Q,d) in res do
    for (P',Q',d') in res do
      if P ≠ P' ∧ eqD d d' = true ∧ Q ≠ Q' ∧ P.length ≤ P'.length then IO.println s!"SAME DESC, OTHER LIMIT: {sh' (P.drop 3)} // {sh' (P'.drop 3)}"
      if P ≠ P' ∧ eqD d d' = false ∧ Q = Q' then IO.println "IMPOSSIBLE"
end Count
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
