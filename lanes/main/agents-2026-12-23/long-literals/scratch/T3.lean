import UniqWay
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
open PointerCover.Stack in
/-- all pointer words: letter at place i is 0..i -/
def lets (d : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => (lets d n).flatMap fun w => (List.range (n+d)).map fun a => w ++ [a]
def pU (w : List ℕ) : Pat := (List.range w.length).map fun i => nodeRow ((w.getD i 0)+3) (i+4)
def lead (o : ONote) : ONote := match o with | .zero => .zero | .oadd e _ _ => e
#eval IO.println s!"{repr (RawPointerWords.decode (stem ++ pU [0,1,0,2]))}  {pureOK (stem++pU [0,1,0,2])}"
def wt' : PointerCover.Stack.Script → ℕ
  | .nil => 0
  | .say _ => 1
  | .seq s t => wt' s+wt' t
  | .loop s a => wt' s+wt' a
#eval do
  for n in [1,2,3,4,5,6,7,8] do
    let mut short := 0
    let mut heavy := 0
    let mut eq := 0
    let mut tot := 0
    for w in lets 1 n do
      let c := PointerCover.Stack.code (RawPointerWords.decode (stem ++ pU w))
      let o := (PointerCover.Stack.cnf c).1
      let m := nN (lead o)
      tot := tot+1
      if wt' c > n+1 then
        heavy := heavy+1
        if heavy < 4 then IO.println s!"HEAVY {w} {wt' c}"
      if nN o > n+1 then
        short := short+1
        if short < 6 then IO.println s!"SHORT {w} {m} {repr o}"
      if m = n then eq := eq+1
    IO.println s!"{n}: {tot} short {short} heavy {heavy} equal {eq}"
