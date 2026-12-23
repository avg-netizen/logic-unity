import WqoYprog
import LogicUnity.CrossRepo.RoadCrossRootWqoXout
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
namespace Wide
def tm {α} [Inhabited α] (s : String) (f : Unit → α) (g : α → String) : IO Unit := do
  let t0 ← IO.monoMsNow
  let r := f ()
  IO.println s!"{s}: {g r}"
  let t1 ← IO.monoMsNow
  IO.eprintln s!"  {t1-t0} ms"
#eval tm "expQ wide" (fun _ => expQF wideB.rows) (fun r => toString r.isSome)
#eval tm "expQ take 14" (fun _ => expQF (wideB.rows.take 14)) (fun r => toString r.isSome)
#eval tm "pw all" (fun _ => (List.range 18).map fun i => (Co.pw (4+i) (wideB.rows.drop i)).isSome) (fun r => toString r)
#eval tm "pw pre" (fun _ => (List.range 16).map fun i => (Co.pw 7 ((wideB.rows.drop 3).take i)).isSome) (fun r => toString r)
#eval tm "letter" (fun _ => rdF (cpB 1).rows) (fun r => toString r.isSome)

end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
