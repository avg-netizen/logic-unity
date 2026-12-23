import LogicUnity.CrossRepo.RoadCrossRootPlainRunProof
import LogicUnity.CrossRepo.RoadCrossRootPlainRunJointProof
import LogicUnity.CrossRepo.RoadCrossRootOpsEx

/-! The sentence over `LongestTower` needs "reached from the chain": a valid tape with 4 rows has the rank ω^ω, above the tower of one letter ω, and below ε₀. -/
namespace Audit21
open LogicUnity.CrossRepo.RoadCrossRoot LogicUnity.CrossRepo.RoadCrossRoot.Plain
open Ordinal
open scoped Ordinal

theorem four_rows : ∃ (P : Plain.Tape) (x : Ordinal.{0}), Plain.Valid P ∧ Plain.PlainRank P x ∧ P.length ≤ 1+3 ∧ x < ε₀ ∧ PlainArith.tower 1 1 < x := by
  obtain ⟨p, r, l, -⟩ := Calc.Gen.power_short
  refine ⟨_, _, valid_iff.mpr p.valid, (PlainMain.rank_iff p.valid).mpr r, l.le, ?_, ?_⟩
  · calc ω^ω < ω^(ε₀ : Ordinal.{0}) := (opow_lt_opow_iff_right one_lt_omega0).mpr (omega0_lt_epsilon 0)
      _ = ε₀ := omega0_opow_epsilon 0
  · simpa [PlainArith.tower] using (opow_lt_opow_iff_right one_lt_omega0).mpr one_lt_omega0
end Audit21
#print axioms Audit21.four_rows
