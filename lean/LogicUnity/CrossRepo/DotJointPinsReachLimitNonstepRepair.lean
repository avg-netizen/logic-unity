import LogicUnity.CrossRepo.DotJointPinsReachLimitPlanPinnedFix

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitNonstepRepair
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPlan DotJointPinsReachLimitPlanFixed DotJointPinsReachLimitPlanLower
open DotJointPinsReachLimitPlanPinnedFix DotJointPinsReachLimitOriginOrder
open DotJointPinsReachLimitPlainRows
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d q t δ u k l c : Ω}

/-- The repair rule for all positive rows follows by induction on
roof and root, given the source rows. This no longer requires any
restriction on the number or ordering of earlier cofinal pinned limits. -/
theorem repair_from_nonstep_rows (U : QuietObstruction q d t δ)
    (M : AnyMotion (o) d u) (K : u ⋖ k) (KL : k ≤ l) (R : Reach u l) (T : l ≤ t)
    (RS : SourceRow (o) d u t δ)
    (Rows : ∀ a < u, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (Earlier : EarlierSourceTests (o) d u t δ) :
    RepairPlans (o) d u k l c t δ := by
  classical
  suffices H : ∀ c u, AnyMotion (o) d u → SourceRow (o) d u t δ →
      (∀ a < u, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ) →
      EarlierSourceTests (o) d u t δ → Reach u l →
      ∀ k, u ⋖ k → k ≤ l → RepairPlans (o) d u k l c t δ by
    exact H c u M RS Rows Earlier R k K KL
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro u
    induction u using WellFoundedLT.induction with
    | ind u iv =>
      intro M RS Rows Earlier R K₀ K KL
      have SB : SourceRowsBefore (o) d u t δ := fun _ L A R => Rows _ L (no_step_of_reach R L) A
      have Sm : ∀ z < c, RepairPlans (o) d u K₀ l z t δ :=
        fun _ L => ih _ L _ M RS Rows Earlier R _ K KL
      have Lp : EarlierRepairPlans (o) d u l c t δ := by
        intro a L Ma Ra k K KL
        exact iv _ L Ma (Rows _ L (no_step_of_reach Ra (K.lt.trans_le KL)) Ma) (fun _ m => Rows _ (m.trans L))
          (fun _ m => Earlier _ (m.trans L)) Ra _ K KL
      by_cases Q : ReachCofinal u u
      · exact cofinal_plan_from_lower hreg U M Q K KL R T RS SB Earlier
          (marked_fix_from_smaller_plans hreg U M RS SB K T R Sm) Lp
      by_cases P : IncomingPin d u
      · obtain ⟨b,Pin⟩ := P
        rcases greatest_or_cofinal_origins hreg Pin with ⟨b,B,Max⟩|C
        · have Old : ∀ z < c, EarlierRepairPlans (o) d u l z t δ := by
            intro z Z a L Ma Ra k K KL
            exact ih _ Z _ Ma (Rows _ L (no_step_of_reach Ra (K.lt.trans_le KL)) Ma) (fun _ m => Rows _ (m.trans L))
              (fun _ m => Earlier _ (m.trans L)) Ra _ K KL
          exact pinned_plan_from_lower hreg U M B K KL R T RS SB Earlier
            (marked_fix_with_greatest_origin hreg U M RS Q B Max SB K T R Sm Old) Lp
        exact (Q (fun a L => (C _ L).elim (fun w ⟨r,G⟩ => ⟨w,r,G.lt,G.reach⟩))).elim
      exact noncofinal_plain_plan hreg U M Q P K KL R T RS

#print axioms repair_from_nonstep_rows
end LogicUnity.CrossRepo.DotJointPinsReachLimitNonstepRepair
