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
def aB : Bl := .leaf atomRows
def mx : Bl := .mul aB seedB
def px : Bl := .pow aB seedB
def pieces (n : String) (B : Bl) : IO Unit := do
  let P := stem ++ B.rows
  IO.println s!"{n} {P.length} rows {repr P}"
  tm "  leaf" fun _ => toString (leafCF P)
  tm "  om0" fun _ => toString (omegaB (askB leafCF 0) P)
  tm "  sum0" fun _ => toString (anyT (sumB (askB leafCF 0) P) P.length)
  tm "  back0" fun _ => toString (backB (askB leafCF 0) P)
#eval pieces "stub mx" (.stub mx)
#eval pieces "row mx cp" (.row mx (.cp (.st .eps)))
#eval pieces "seed ov mx" (.row seedB (.ov (.st .eps) mx))
#eval pieces "e0 ov mx" (.row e0B (.ov (.st .eps) mx))
#eval tm "ask2" fun _ => toString (askB leafCF 2 (stem ++ (Bl.stub mx).rows))
#eval (Bl.row e0B (.ov (.st .eps) (.mul seedB seedB))).rows.length
#eval (Bl.row (.leaf atomRows) (.ov (.st .eps) (.mul seedB seedB))).rows.length

end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
