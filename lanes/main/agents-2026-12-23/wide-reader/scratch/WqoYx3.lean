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
def got (P : Pat) : Te NA := (valWF 1 P).getD .z
def lo : Te NA := got (stem++(wA (.ix lowT)).rows)
def st : Te NA := got stubP
#eval timed "add" fun _ => toString (tapeT (Te.add lo st)).length ++ sh (some (Te.add lo st))
#eval timed "add" fun _ => toString (tapeT (Te.add st lo)).length ++ sh (some (Te.add st lo))
#eval timed "leaf of sum" fun _ => sh (leafWF (tapeT (Te.add st lo)))
#eval timed "1" fun _ => sh (valWF 1 (tapeT (Te.add st lo)))
#eval timed "2" fun _ => sh (valWF 2 (tapeT (Te.add st lo)))
#eval timed "mul leaf" fun _ => toString (tapeT (Te.mulT st lo)).length ++ sh (leafWF (tapeT (Te.mulT st lo)))
#eval timed "pow leaf" fun _ => toString (tapeT (Te.opowT st lo)).length ++ sh (leafWF (tapeT (Te.opowT st lo)))
#eval timed "can wide" fun _ => sh ((runW 1 wideP).bind (valWF 1))

end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
