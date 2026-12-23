import UniqForm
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
def mv (p q : Mixed) (ks : List Mixed) (w : List ℕ) : Mixed :=
  .move p q ks.length (fun i => ks.getD i.1 .seed) w
def al (d : ℕ) (w : List ℕ) : Bool :=
  let v := lower d w
  (List.range v.length).all fun j => v[j]! = 0 || (3 ≤ v[j]! && v[j]! < j+3)
def wl (d : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => (wl d n).flatMap fun w => ((List.range (d+n+4)).map fun x => w ++ [x]).filter (al d)
def wordsD (d n : ℕ) : List (List ℕ) := (List.range (n+1)).flatMap (wl d)
#eval (wordsD 1 2, (wordsD 1 3).length,(wordsD 2 3).length,(wordsD 1 4).length)
open PointerCover.Stack in
def chkM (nm : String) (l : List Mixed) : IO (List Mixed) := do
  let mut n := 0
  let mut eq := 0
  let mut keep := []
  let mut bad := 0
  for m in l do
    let U := (m.tape epsStep).drop 3
    match describe (epsStep 5) (stem ++ U) with
    | none => pure ()
    | some w =>
      n := n+1
      if cE w = U.length then
        eq := eq+1
        keep := m::keep
      if U.length < cE w then
        bad := bad+1
        if bad < 6 then IO.println s!"BAD {nm} rows {U.length} cost {cE w} plain {(blkW w).length} {cd' U}"
  IO.println s!"{nm}: {l.length} tried {n} read {eq} equal {bad} short"
  return keep
where cd' (U : Pat) : String := toString (U.map fun r => (r.1.filter (2 < ·)).dropLast.dropLast)
open PointerCover.Stack in
#eval show IO Unit from do
  let m0 : Mixed := mv .seed .seed [] []
  let k ← chkM "first" ([Mixed.seed,.raise .seed] ++ (wordsD 1 4).map (fun w => mv .seed .seed [.seed] w) ++ (wordsD 2 3).map fun w => mv .seed .seed [.seed,m0] w)
  let _ ← chkM "parts" ([m0,.raise m0].flatMap fun p => [Mixed.seed,m0].flatMap fun q => [[Mixed.seed],[Mixed.seed,m0]].flatMap fun ks => (wordsD ks.length 2).map fun w => mv p q ks w)
  let _ ← chkM "raise" ([Mixed.seed,m0].flatMap fun p => [Mixed.seed,m0].map fun q => .raise (mv p q [.seed] .nil))
  let ss : List Src := [.seed,.mv .seed .seed]
  let s2 := ss ++ ss.flatMap fun p => ss.map fun q => Src.mv p q
  let s3 := s2 ++ s2.flatMap fun p => s2.map fun q => Src.mv p q
  for p in s3 do
    if p.lv4.isSome then
      let a := cE (form p.term)
      let b := (Src.im4 epsStep p).length
      if b < a then IO.println s!"SRC BAD {b} {a}"
  IO.println s!"sources {s3.length} {(s3.filter fun p => p.lv4.isSome).length}"
