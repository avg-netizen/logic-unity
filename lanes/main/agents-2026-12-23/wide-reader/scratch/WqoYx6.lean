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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (unlayer)
def lg (s : String) : IO Unit := do
  let h ← IO.FS.Handle.mk "/tmp/claude-1002/s/862958720427/scratchpad/x6.txt" .append
  h.putStrLn s
def cuts (U : Pat) : List (ℕ × Bool × Bool) := (List.range U.length).filterMap fun i => if i = 0 then none else
  let a := decide (U = product (U.take i) (unlayer 0 i (U.drop i)))
  let b := decide (U = layer 1 (U.take i) (unlayer 1 i (U.drop i)))
  if a || b then some (i,a,b) else none
def rep (s : String) (P : Pat) : IO Unit := do
  let U := P.drop 3
  lg s!"{s}: rows {P.length} stem {decide (P = stem ++ U)} self {decide (U = Calc.ready U.dropLast)} cuts {cuts U} valid {OmegaLinedSeeds.patternSyntax P} case {repr (decide (Raw.case P = .successor))}"
  lg s!"  omega {omegaB (fun _ => none) P} sum {anyT (sumB (fun _ => none) P) P.length} child {(Compose.childOf P).map List.length}"
  lg s!"  end {(endF (tapeFuel P.length) P).isSome}"
def ch (P : Pat) : Pat := (Compose.childOf P).getD []
def A1 : Pat := stem ++ product stubB.rows (pb epsStep 0)
def A2 : Pat := stem ++ product (pb epsStep 0) stubB.rows
def A3 : Pat := stem ++ layer 1 (pb epsStep 0) stubB.rows
def A4 : Pat := stem ++ layer 1 stubB.rows (pb epsStep 0)
#eval rep "A1" A1
#eval rep "A1c" (ch A1)
#eval rep "A1cc" (ch (ch A1))
#eval rep "A2" A2
#eval rep "A2c" (ch A2)
#eval rep "A3" A3
#eval rep "A4" A4

end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
