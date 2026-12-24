import LogicUnity.CrossRepo.RoadCrossRootOrdETest
/-!
# CROSS-ROOT: tapes outside `OrdE`

Two valid tapes, found by the test of `RoadCrossRootOrdETest` and checked by the kernel.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OrdETest
open RawBLPWellFormed LogicUnity.TrackA LogicUnity.TrackA.Raw BOPath.Above.Product OutsideFour RawStableFrontier LogicUnity.Lanes.AstraA2
/-- `S (0,1,2,3,4,5)/3 (0,1,2,3,5,6)/3 (4,5,6,7)/1 (0,1,2,5,7,8)/3`, 7 rows. -/
def outT : Pat := stem ++ [([0,1,2,3,4,5],3),([0,1,2,3,5,6],3),([4,5,6,7],1),([0,1,2,5,7,8],3)]
/-- `lapT` and one more closing row, 8 rows. -/
def nextT : Pat := lapT ++ [([0,1,2,6,8,9],3)]
theorem outT_spec : outT.length = 7 ∧ Valid outT ∧ Stable outT ∧ ¬ OrdE outT :=
  ⟨rfl,valid_iff_syntax.mpr (by decide),stable_of_local (by decide),noE (k:=9) (by decide +kernel)⟩
theorem nextT_spec : nextT.length = 8 ∧ Valid nextT ∧ Stable nextT ∧ ¬ OrdE nextT :=
  ⟨rfl,valid_iff_syntax.mpr (by decide),stable_of_local (by decide),noE (k:=9) (by decide +kernel)⟩
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OrdETest
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OrdETest.outT_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OrdETest.nextT_spec
