import WqoXfast
import LogicUnity.CrossRepo.RoadCrossRootWqoWex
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
def tm (n : String) (f : Unit → String) : IO Unit := do
  let t0 ← IO.monoMsNow
  let s := f ()
  IO.print s!"{n}: {s}"
  let t1 ← IO.monoMsNow
  IO.println s!"  ms {t1-t0}"
def pieces (n : String) (B : Bl) : IO Unit := do
  let P := stem ++ B.rows
  IO.println s!"{n} {P.length} rows ex {B.ex.isSome}"
  tm "  leaf" fun _ => toString (leafCF P)
  tm "  om0" fun _ => toString (omegaB (askB leafCF 0) P)
  tm "  sum0" fun _ => toString (anyT (sumB (askB leafCF 0) P) P.length)
  tm "  back0" fun _ => toString (backB (askB leafCF 0) P)
#eval pieces "e0 ov ss" (.row e0B (.ov (.st .eps) (.mul seedB seedB)))
#eval pieces "e0 ov atom*seed" (.row e0B (.ov (.st .eps) (.mul (.leaf atomRows) seedB)))

end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
