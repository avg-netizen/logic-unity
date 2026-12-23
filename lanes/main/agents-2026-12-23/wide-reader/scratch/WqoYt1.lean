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
def tst (s : String) (U : Pat) : IO Unit := do
  let t0 ← IO.monoMsNow
  let r := rdF U
  let c := match r with | some t => (Tm.wt t) | none => 0
  IO.println s!"{s} rows {U.length} wt {c} some {r.isSome}"
  let t1 ← IO.monoMsNow
  IO.println s!"  {t1-t0} ms"
#eval tst "eps0" e0B.rows
#eval tst "seed" seedB.rows
#eval tst "stub" stubB.rows
#eval tst "low" (wA (.ix lowT)).rows

end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
