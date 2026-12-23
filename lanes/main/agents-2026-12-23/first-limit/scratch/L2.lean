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
def nest : ℕ → Pat | 0 => [nodeRow 3 4] | n+1 => Calc.ready (nest n)
def _root_.main (a : List String) : IO Unit := do
  for k in List.range 7 do
    let P := stem ++ nest k
    let (n,l) := go 0 P []
    IO.println s!"nest {k}: {P.length}->{(l.headD []).length} n={n} {sh' (P.drop 3)} => {sh' ((l.headD []).drop 3)}"
  let N := (a.headD "6").toNat!
  let mut lev : List Pat := [stem]
  for r in List.range (N-3) do
    lev := lev.flatMap extz
    let mut best := 0; let mut bl := 0
    let mut bP : Pat := []; let mut lP : Pat := []
    for P in lev do
      let (n,l) := go 0 P []
      let m := (l.headD []).length
      if n > best then best := n; bP := P
      if m > bl then bl := m; lP := P
    IO.println s!"rows {r+4}: {lev.length} stable linked; most calls {best} {sh' (bP.drop 3)} ; longest end {bl} {sh' (lP.drop 3)}"
    (← IO.getStdout).flush
end Count
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
