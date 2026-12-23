import WqoYrun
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
namespace Wide
mutual
def shA : At → String
  | .sd => "C"
  | .ix c => "e[" ++ shT c ++ "]"
  | .mv i p q c => s!"m{i}(" ++ shA p ++ "," ++ shA q ++ ";" ++ shT c ++ ")"
def shT : Tm → String
  | .z => "0"
  | .pw .z .z => "1"
  | .pw e .z => "w^(" ++ shT e ++ ")"
  | .pw .z r => "1+" ++ shT r
  | .pw e r => "w^(" ++ shT e ++ ")+" ++ shT r
  | .at a .z => shA a
  | .at a r => shA a ++ "+" ++ shT r
end
def sh (t : Option (Te NA)) : String := match t with | none => "none" | some t => shT (back t)
def exs : List (String × Pat) := [("low",stem++(wA (.ix lowT)).rows),("stub",stubP),("wide",wideP),("new0",stem++(newB 0).rows)]
def timed (s : String) (f : Unit → String) : IO Unit := do
  let t0 ← IO.monoMsNow
  let r := f ()
  IO.println s!"{s}: {r}"
  let t1 ← IO.monoMsNow
  IO.println s!"    {t1-t0} ms"
def terms : IO Unit := do
  for (s,P) in exs do
    timed s fun _ => s!"rows {P.length} rank {sh (valWF 4 P)}"
    timed (s++" canonical") fun _ => match runW 4 P with
      | none => "none"
      | some Q => s!"rows {Q.length} same tape {decide (Q = P)} own value {decide (runW 4 Q = some Q)} rank {sh (valWF 4 Q)}"
#eval terms
def ops : IO Unit := do
  for (s,P) in exs do
    for (s',Q) in exs do
      match valWF 4 P, valWF 4 Q with
      | some t, some u =>
        IO.println s!"{s} {s'}: cmp {repr (Te.cmp t u)}"
        for (o,v) in [("+",Te.add t u),("*",Te.mulT t u),("^",Te.opowT t u)] do
          timed s!"  {s}{o}{s'}" fun _ =>
            let R := tapeT v
            let v' := valWF 8 R
            s!"rank {sh (some v)} rows {R.length} read {decide (v' = some v)} above {repr (Te.cmp t v)} {repr (Te.cmp u v)}"
      | _, _ => IO.println "none"
#eval ops

end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
