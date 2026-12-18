
import LogicUnity.CrossRepo.DotBuchholzReferenceCut
import LogicUnity.CrossRepo.BOCalibrationEndpoint

namespace LogicUnity.CrossRepo.DotBuchholzReference
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open BOCalibrationEndpoint
open scoped Ordinal

/-- Comparison of the two actual named domains reduces to domination of
their specified natural-indexed cofinal families, in opposite directions.
No equality or well-ordering hypothesis is an argument to the theorem. -/
theorem calibration_cut_iff :
    HasRankRaw Named.bo O ↔
    (∀ m, ∃ n,fundamentalGain m < index (level n)) ∧
    (∀ n, ∃ m,index (level n) < fundamentalGain m) := by
  have F (m : ℕ) : fundamentalGain m<BOGainSeriesValue.ν :=
    BOGainMultiplication.gain_strict_below_compact_limit _
  have S (n : ℕ) : index (level n)<O := Ordinal.typein_lt_type _ _
  constructor
  · intro rk
    have eq := hasRankRaw_unique BOGainMultiplication.bo_has_compact_rank rk
    refine ⟨fun m => ?_,fun n => ((calibration_iff O).mp rk).2 _ (S n)⟩
    have h : fundamentalGain m < O := (F m).trans_eq eq
    rw [level_sup] at h
    exact Ordinal.lt_iSup_iff.mp h
  · rintro ⟨up,dn⟩
    refine (calibration_iff O).mpr ⟨fun m => ?_,fun a ha => ?_⟩
    · obtain ⟨n,e⟩ := up m
      exact (e.trans (S n)).le
    · rw [level_sup] at ha
      obtain ⟨n,e⟩ := Ordinal.lt_iSup_iff.mp ha
      obtain ⟨m,l⟩ := dn n
      exact ⟨m,e.trans l⟩

#print axioms calibration_cut_iff
end LogicUnity.CrossRepo.DotBuchholzReference

