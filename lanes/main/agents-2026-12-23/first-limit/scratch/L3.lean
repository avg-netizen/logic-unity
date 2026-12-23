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
def subz (n : ℕ) : List (List ℕ) := (List.range n).foldr (fun x L => L.map (x :: ·) ++ L) [[]]
def lnk (r : Row×ℕ) : Bool := (r.1.all (3 ≤ ·) && r.2+3 ≤ r.1.length) || (r.2 == 3 && r.1.length == 6 && r.1.take 3 == [0,1,2])
def extz (P : Pat) : List Pat := ((subz (P.length+1)).flatMap fun s => [1,2,3,4,5].map fun l => P ++ [(s++[P.length+1,P.length+2],l)]).filter fun Q => (match Q.getLast? with | some r => formOK r | none => true) && OmegaLinedSeeds.patternSyntax Q && stableOK Q
def kids (cap : ℕ) (P : Pat) : List Pat := match Raw.case P with
  | .limit => (List.range 4).filterMap fun m => (rawStep P m).filter (·.length ≤ cap)
  | _ => ((rawStep P 0).filter (·.length ≤ cap)).toList
def _root_.main (a : List String) : IO Unit := do
  let i0 := (a.headD "1").toNat!; let cap := (a.getD 1 "9").toNat!; let nodes := (a.getD 2 "20000").toNat!
  let root := family epsStep i0
  let mut seen : Std.HashSet Pat := {}
  let mut q : List Pat := [root]
  let mut best : Std.HashMap ℕ (ℕ × Pat) := {}
  let mut lng : Std.HashMap ℕ (ℕ × Pat) := {}
  let mut cnt := 0
  while !q.isEmpty && cnt < nodes do
    let mut nx : List Pat := []
    for P in q do
      if seen.contains P then continue
      seen := seen.insert P
      cnt := cnt+1
      if cnt ≥ nodes then break
      if P.take 3 = stem && (P.drop 3).all formOK then
        let (n,l) := go 0 P []
        let m := (l.headD []).length
        let r := P.length
        if (best.getD r (0,[])).1 < n then best := best.insert r (n,P)
        if (lng.getD r (0,[])).1 < m then lng := lng.insert r (m,P)
      nx := (kids cap P) ++ nx
    q := nx
  IO.println s!"root {root.length} rows, seen {seen.size}, left {q.length}"
  for r in List.range (cap+1) do
    if let some (n,P) := best[r]? then IO.println s!"rows {r}: most calls {n} {sh' (P.drop 3)}"
    if let some (n,P) := lng[r]? then IO.println s!"rows {r}: longest end {n} {sh' (P.drop 3)}"
end Count
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
