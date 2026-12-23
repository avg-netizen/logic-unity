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
mutual
def shA : At → String
  | .sd => "C"
  | .ix c => "e[" ++ shT c ++ "]"
  | .mv i p q c => s!"m{i}(" ++ shA p ++ "," ++ shA q ++ ";" ++ shT c ++ ")"
def shT : Tm → String
  | .z => "0"
  | .pw e r => "w^(" ++ shT e ++ ")+" ++ shT r
  | .at a r => shA a ++ "+" ++ shT r
end
def tst (s : String) (B : Bl) : IO Unit := do
  let t0 ← IO.monoMsNow
  let r := rdF B.rows
  IO.println s!"{s} rows {B.rows.length}: {(r.map shT).getD "none"}"
  let t1 ← IO.monoMsNow
  IO.println s!"  {t1-t0} ms"
#eval tst "eps0" e0B
#eval tst "seed" seedB
#eval tst "stub" stubB
#eval tst "low" (wA (.ix lowT))
#eval tst "low+1" (.mul (wA (.ix lowT)) e0B)
#eval tst "wide" wideB
#eval tst "new0" (newB 0)
#eval tst "new1" (newB 1)
#eval tst "wide^seed" (.pow wideB seedB)
#eval tst "slf wide" (.slf wideB)
#eval tst "ins" (wA (.mv 1 .sd .sd (.at .sd oneT)))
#eval tst "ins low" (wA (.mv 0 (.ix (.at .sd lowT)) .sd oneT))

end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
