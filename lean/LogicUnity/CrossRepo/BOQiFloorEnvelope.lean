import LogicUnity.CrossRepo.BOQiGrowthHierarchy

/-! The five-row floor is an input-shift envelope for the seven-row
p_BO. This tightens the additive index in the dyadic F comparison. -/
namespace LogicUnity.CrossRepo.BOQiFloorEnvelope

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open RawBLPWellFormed BOGainLimit BOQiGrowth BOQiGrowthHierarchy QiEvaluator
open LaverFBridge AppDyadicCritical

private theorem floor_tag : Raw.case Floor.F=.limit := by decide

theorem floor_is_bare {m out : ℕ} (run : Computes Floor.F m out) :
    Computes (Floor.bare (2^m)) m out :=
  (comp_limit_iff floor_tag (Floor.spread m)).mp run

theorem bo_is_bare {m out : ℕ} (run : Computes Named.bo m out) :
    Computes (Floor.bare (2^m+1)) m out :=
  paired_to_bare ((comp_limit_iff Named.named_cases.1 (Named.E_bo m)).mp run)

private theorem bare_prefix {a b : ℕ} (le : a≤b) : Floor.bare a <+: Floor.bare b := by
  induction le with
  | refl => exact List.prefix_rfl
  | step h ih =>
    exact ih.trans (by simp only [Floor.bare,Named.pairs,←List.append_assoc];exact List.prefix_append ..)

theorem floor_same_input_below {m f b : ℕ} (floor : Computes Floor.F m f)
    (bo : Computes Named.bo m b) : f<b := by
  have hm := floor.positive.1
  let k := (2:ℕ)^m
  have e₁ : ρ k m=f := (run_ρ k hm).functional (floor_is_bare floor)
  have e₂ : ρ (k+1) m=b := (run_ρ (k+1) hm).functional (bo_is_bare bo)
  have kt : 2≤2^m := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hm
  have fast : ρ k (ρ k m)≤ρ (k+1) m :=
    (iter_count_mono (ρ_expansive k) m kt : iter (ρ k) 2 m≤_).trans (iterate_previous_le k hm)
  have grow := (run_ρ k (run_ρ k hm).positive.2).input_lt_output
  exact e₂ ▸ (e₁ ▸ (grow.trans_le fast))

theorem bo_below_floor_next_input {m b f : ℕ} (bo : Computes Named.bo m b)
    (floor : Computes Floor.F (m+1) f) : b<f := by
  have hm := bo.positive.1
  have pre : Floor.bare (2^m+1) <+: Floor.bare (2^(m+1)) := by
    apply bare_prefix
    rw [pow_succ]
    have pos := Nat.two_pow_pos m
    omega
  let k := (2:ℕ)^(m+1)
  obtain ⟨x,h,_,lt⟩ := (floor_is_bare floor).prefix_input_down
    (Two.bare_under k).2.1 (Two.bare_under k).2.2 pre
      (Two.bare_under (2^m+1)).2.1.base_len hm (Nat.le_succ m)
  exact ((bo_is_bare bo).functional h).symm ▸ lt (Nat.lt_succ_self _)

/-- The p_BO numerical lower bound needs only F(m+6), using the
five-row floor at input m+1. The inequality is strict. -/
theorem bo_strict_F6 (H : Leveled) {m b : ℕ} (bo : Computes Named.bo m b) :
    2^b < sig H (uL (m+6)) := by
  obtain ⟨a,rank⟩ := Two.Param.floor_ranked
  obtain ⟨f,run⟩ := computes_of_rank rank (m+1) (Nat.succ_pos _)
  have valid : Valid Floor.F := valid_iff_syntax.mpr (by decide)
  have le := AppDyadicOutputBound.pow_output_le_F H valid run.positive.1 run
  change 2^f ≤ sig H (uL (m+6)) at le
  exact (Nat.pow_lt_pow_right (by decide) (bo_below_floor_next_input bo run)).trans_le le

theorem previous_stage_strict_F6 (H : Leveled) {m z : ℕ} (small : Computes gainLimit m z) :
    2^(iter (ρ (2^m-1)) (2^m-1) z) < sig H (uL (m+6)) := by
  obtain ⟨b,run⟩ := computes_of_rank BOCutSeries.bo_exact_series m small.positive.1
  exact (Nat.pow_le_pow_right (by decide) (bo_iterates_previous_stage run small)).trans_lt
    (bo_strict_F6 H run)

theorem gainTwo_strict_F6 (H : Leveled) {m z : ℕ} (hm : 2≤m)
    (small : Computes gainLimit m z) :
    2^(iter gainTwo (2^m-1) z) < sig H (uL (m+6)) := by
  obtain ⟨b,run⟩ := computes_of_rank BOCutSeries.bo_exact_series m small.positive.1
  exact (Nat.pow_le_pow_right (by decide) (bo_iterates_gainTwo hm run small)).trans_lt
    (bo_strict_F6 H run)

#print axioms floor_same_input_below
#print axioms bo_below_floor_next_input
#print axioms bo_strict_F6
#print axioms previous_stage_strict_F6
#print axioms gainTwo_strict_F6

end LogicUnity.CrossRepo.BOQiFloorEnvelope
