import LogicUnity.CrossRepo.ParamChildBlock
import LogicUnity.CrossRepo.DepthOmega
import LogicUnity.CrossRepo.TransfiniteContexts

/-! A restriction on normal transfers for the second gain. At each
successor the certificate may choose a different depth, even in response
to the prefix. If those depths are bounded below L(1) and the step stops
by the next fixed point, the certificate cannot reach L(1). -/
namespace LogicUnity.CrossRepo.BOTransferCeilings
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61 Proofs.N27
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.OpusA4
open LogicUnity.CrossRepo DepthHierarchy TransfiniteContexts ParamChildBlock

theorem svo_lt_long : smallVeblenOrdinal < longMinimum 1 := by
  obtain ⟨eps,fixed⟩ := longMinimum_one_depths.1
  have h := omega_lt_of_epsilon eps
  rw [←depth_omega_zero]
  exact (((good_depth ω).cal (calibrates 0)).normal.strictMono
    (omega0_pos.trans h)).trans_eq (fixed ω h)

theorem square_lt_long : smallVeblenOrdinal * smallVeblenOrdinal < longMinimum 1 := by
  have eps := longMinimum_one_depths.1.1
  have pr := isPrincipal_mul_omega0_opow_opow (longMinimum 1)
  rw [eps,eps] at pr
  exact pr svo_lt_long svo_lt_long

/-- The point z may be any simultaneous fixed point. This includes
a step to the next range element or next fixed point at any one depth
chosen from the interval, or to the next common fixed point. -/
def StopsAtCommon (F : O → O) (l : O) : Prop :=
  ∀ a < smallVeblenOrdinal, ∀ z, F a < z →
    (∀ d < l, D d (scale 0) z = z) → F (a+1) ≤ z

theorem common_ceiling {F : O → O} (nf : Order.IsNormal F)
    (start : F 0 ≤ smallVeblenOrdinal) {l : O} (lim : IsSuccLimit l)
    (step : StopsAtCommon F l) :
    F smallVeblenOrdinal ≤ D l (scale 0) smallVeblenOrdinal := by
  have normal := ((good_depth l).cal (calibrates 0)).normal
  have common (a : O) := (range_limit lim (calibrates 0) (D l (scale 0) a)).mp ⟨a,rfl⟩
  have bound (a : O) (ha : a ≤ smallVeblenOrdinal) : F a ≤ D l (scale 0) a := by
    induction a using Ordinal.limitRecOn with
    | zero =>
      apply start.trans
      rw [←depth_omega_zero]
      apply (depth_omega_least (calibrates 0)).2
      intro n
      rw [←D_nat]
      exact common 0 n ((natCast_lt_omega0 n).trans_le (omega0_le_of_isSuccLimit lim))
    | add_one a ih =>
      have lt := (lt_add_one a).trans_le ha
      exact step a lt _ ((ih lt.le).trans_lt (normal.strictMono (lt_add_one a))) (common _)
    | limit a l' ih =>
      apply (nf.le_iff_forall_le l').mpr
      intro b hb
      exact (ih b hb (hb.le.trans ha)).trans (normal.monotone hb.le)
  exact bound _ le_rfl

theorem bounded_depth_ceiling {F : O → O} (nf : Order.IsNormal F)
    (start : F 0 ≤ smallVeblenOrdinal) {b : O} (small : b < longMinimum 1)
    (step : StopsAtCommon F b) : F smallVeblenOrdinal < longMinimum 1 := by
  obtain ⟨eps,fixed⟩ := longMinimum_one_depths.1
  have pr := isPrincipal_add_omega0_opow (longMinimum 1)
  rw [eps] at pr
  have lt := pr small (omega_lt_of_epsilon eps)
  have ge : b ≤ b+ω := le_self_add
  have cap := common_ceiling nf start (isSuccLimit_add b isSuccLimit_omega0)
    (fun a ha z hz h => step a ha z hz (fun d hd => h d (hd.trans_le ge)))
  exact cap.trans_lt ((((good_depth (b+ω)).cal (calibrates 0)).normal.strictMono
    svo_lt_long).trans_eq (fixed _ lt))

/-- A concrete necessary test for any proposed transfer through L(1). -/
theorem must_skip {F : O → O} (nf : Order.IsNormal F) (start : F 0 ≤ smallVeblenOrdinal)
    (target : longMinimum 1 ≤ F smallVeblenOrdinal) {b : O} (small : b < longMinimum 1) :
    ∃ a < smallVeblenOrdinal, ∃ z, F a < z ∧ (∀ d < b, D d (scale 0) z = z) ∧ z < F (a+1) := by
  by_contra! h
  exact target.not_gt (bounded_depth_ceiling nf start small h)

#print axioms square_lt_long
#print axioms common_ceiling
#print axioms bounded_depth_ceiling
#print axioms must_skip
end LogicUnity.CrossRepo.BOTransferCeilings
