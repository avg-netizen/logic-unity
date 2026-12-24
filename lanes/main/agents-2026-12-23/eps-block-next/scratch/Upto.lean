import RoadCrossRootEpsNext
-- how far the standard table reaches above C (scratch, for the note)
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.EpsNext
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Alexander313.Carlson (coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
/-- The standard table reaches from C up to `ε_(C·2)`. -/
theorem table_upto {a : O} (lo : coreBound ≤ a) (hi : a < coreBound+coreBound) : ∃ k, Block (tabS k) (ε_ a) := by
  have c : Covers epsStep εF (stdTab epsStep epsStep) (ε_ a) := by
    refine stdTab_band epsilon_jump epsilon_jump (feeds_self _) 0 ?_ ?_
    · exact core_epsilon.symm.trans_le (epsilon_jump.normal.strictMono.monotone lo)
    · refine epsilon_jump.normal.strictMono (hi.trans_le ?_)
      change coreBound+coreBound ≤ offset εF coreBound + coreBound
      rw [offset_fixed epsilon_jump.normal core_epsilon]
      exact add_le_add_left le_self_add _
  exact cl_eps (cl_run (y:=a) epsilon_jump epsilon_jump [] c) (omega0_opow_epsilon a)

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.EpsNext
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.EpsNext.table_upto
