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
def lg (s : String) : IO Unit := do
  let h ← IO.FS.Handle.mk "/tmp/claude-1002/s/862958720427/scratchpad/x5.txt" .append
  h.putStrLn s
def nwt (B : Pat) : Pat := stem ++ product B (pb epsStep 0)
#eval lg s!"pb rows {(pb epsStep 0).length} atomRows {atomRows.length}"
#eval lg s!"wide pb {(rdF (pb epsStep 0)).isSome}"
#eval lg s!"leafCF {leafCF (nwt stubB.rows)}"
#eval lg s!"child {(Compose.childOf (nwt stubB.rows)).map List.length}"
#eval lg s!"child2 {((Compose.childOf (nwt stubB.rows)).bind Compose.childOf).map List.length}"
#eval lg s!"child3 {(((Compose.childOf (nwt stubB.rows)).bind Compose.childOf).bind Compose.childOf).map List.length}"
#eval lg s!"ask1 {askB leafCF 1 (nwt stubB.rows)}"
#eval lg s!"ask2 {askB leafCF 2 (nwt stubB.rows)}"
#eval lg s!"ask3 {askB leafCF 3 (nwt stubB.rows)}"
#eval lg s!"other order {((Compose.childOf (stem ++ product (pb epsStep 0) stubB.rows)).map List.length)}  leaf {leafCF (stem ++ product (pb epsStep 0) stubB.rows)}"
#eval lg s!"other order ask1 {askB leafCF 1 (stem ++ product (pb epsStep 0) stubB.rows)}"
#eval lg s!"pow ask1 {askB leafCF 1 (stem ++ layer 1 (pb epsStep 0) stubB.rows)}"

end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
