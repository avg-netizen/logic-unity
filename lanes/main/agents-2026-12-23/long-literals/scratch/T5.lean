import UniqMix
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
def lenS : Src → ℕ
  | .seed => 5
  | .mv p q => (seqB epsStep (List.replicate (lenS p) ([0,1,2,3,4,5],3)) ((Src.lv4 p).getD 0) (Src.ht4 (.mv p q))).length + stL 0 (lenS p) (lenS q)
#eval show IO Unit from do
  let ss : List Src := [.seed,.mv .seed .seed]
  let s2 := ss ++ ss.flatMap fun p => ss.map fun q => Src.mv p q
  let s3 := (s2 ++ s2.flatMap fun p => s2.map fun q => Src.mv p q).dedup
  for p in s2 do
    if p.lv4.isSome then IO.println s!"{lenS p} {(Src.im4 epsStep p).length} lv {p.lv4} ht {Src.ht4 p}"
  let mut adm := 0
  let mut none := 0
  let mut same := 0
  let mut less := 0
  let mut bad := 0
  let mut lvbad := 0
  for p in s3 do
    for q in s3 do
      let m := Src.mv p q
      if m.lv4.isSome then
        adm := adm+1
        let w := form m.term
        match sO w with
        | .none => none := none+1; if none < 5 then IO.println s!"NONE {lenS m}"
        | some r =>
          if r = m then same := same+1
          else if lenS r ≤ lenS m then less := less+1
          else bad := bad+1; if bad < 5 then IO.println s!"LONGER {lenS r} {lenS m}"
          if r.lv4 ≠ m.lv4 then lvbad := lvbad+1
  IO.println s!"sources {s3.length} admitted {adm} none {none} same {same} shorter {less} longer {bad} level {lvbad}"
