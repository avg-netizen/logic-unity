import WqoYall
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
def lg (f : Unit → String) : IO Unit := do
  let t0 ← IO.monoMsNow
  let s := f ()
  IO.println s
  let t1 ← IO.monoMsNow
  let h ← IO.FS.Handle.mk "/tmp/claude-1002/s/862958720427/scratchpad/x7.txt" .append
  h.putStrLn s!"{s} [{t1-t0} ms]"
#eval lg fun _ => s!"same tape: wide {decide (runW 1 wideP = some wideP)} low {decide (runW 1 (stem++(wA (.ix lowT)).rows) = some (stem++(wA (.ix lowT)).rows))} new0 {decide (runW 1 (stem++(newB 0).rows) = some (stem++(newB 0).rows))}"
#eval lg fun _ => s!"selfT0 in W {(runW 3 (selfT 0)).isSome}"
#eval lg fun _ => s!"newT in W {(runW 3 newT).isSome}"
#eval lg fun _ => s!"newA in W {(runW 3 newA).isSome}"
#eval lg fun _ => s!"wide block newA {(rdF (newA.drop 3)).isSome} pb {(rdF (pb epsStep 0)).isSome}"
#eval lg fun _ => s!"leafA stub {leafA stubP}"
#eval lg fun _ => s!"leafA wide {leafA wideP}"
#eval lg fun _ => s!"leafA selfT0 {leafA (selfT 0)}"
#eval lg fun _ => s!"leafA newT {leafA newT}"
#eval lg fun _ => s!"leafA newA {leafA newA}"

end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
