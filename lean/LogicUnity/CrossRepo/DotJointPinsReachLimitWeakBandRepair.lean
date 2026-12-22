import LogicUnity.CrossRepo.DotJointPinsReachLimitWeakBandLower
import LogicUnity.CrossRepo.DotJointPinsReachLimitPlanPinnedFix

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitWeakBandRepair
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPlan DotJointPinsReachLimitPlanFixed DotJointPinsReachLimitPlanLower
open DotJointPinsReachLimitPlanPinnedFix DotJointPinsReachLimitOriginOrder
open DotJointPinsReachLimitPlainRows DotJointPinsReachLimitWeakBandLower DotJointPinsReachLimitWeakBasePlan
open DotJointPinsReachLimitPivot
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d q t δ u k l c : Ω}

/-- The repair rule for all positive rows follows by induction on
roof and root, given the source rows. This no longer requires any
restriction on the number or ordering of earlier cofinal pinned limits. -/
theorem weak_repair_from_rows (U : QuietObstruction q d t δ)
    (M : AnyMotion (o) d u) (K : u ⋖ k) (KL : k ≤ l) (R : Reach u l) (T : l ≤ t)
    (RS : SourceRow (o) d u t δ)
    (Rows : ∀ a < u, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (Earlier : EarlierSourceTests (o) d u t δ) :
    WeakBandPlans (o) d d u k l c t δ := by
  classical
  suffices H : ∀ c u, AnyMotion (o) d u → SourceRow (o) d u t δ →
      (∀ a < u, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ) →
      EarlierSourceTests (o) d u t δ → Reach u l →
      ∀ k, u ⋖ k → k ≤ l → WeakBandPlans (o) d d u k l c t δ by
    exact H c u M RS Rows Earlier R k K KL
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro u
    induction u using WellFoundedLT.induction with
    | ind u iv =>
      intro M RS Rows Earlier R K₀ K KL
      have SB : SourceRowsBefore (o) d u t δ := fun _ L A R => Rows _ L (no_step_of_reach R L) A
      have Sm : ∀ z < c, WeakBandPlans (o) d d u K₀ l z t δ :=
        fun _ L => ih _ L _ M RS Rows Earlier R _ K KL
      have Lp : EarlierWeakBandPlans (o) d d u l c t δ := by
        intro a L _ Ma Ra k K KL
        exact iv _ L Ma (Rows _ L (no_step_of_reach Ra (K.lt.trans_le KL)) Ma) (fun _ m => Rows _ (m.trans L))
          (fun _ m => Earlier _ (m.trans L)) Ra _ K KL
      by_cases Q : ReachCofinal u u
      · exact cofinal_weak_band hreg U M M.choose_spec.1 Q K KL R T RS SB Earlier
          (marked_fix_from_smaller_plans hreg U M RS SB K T R (fun _ L => (Sm _ L).standard)) Lp
      by_cases P : IncomingPin d u
      · obtain ⟨b,Pin⟩ := P
        rcases greatest_or_cofinal_origins hreg Pin with ⟨b,B,Max⟩|C
        · have Old : ∀ z < c, EarlierRepairPlans (o) d u l z t δ := by
            intro z Z a L Ma Ra k K KL
            exact (ih _ Z _ Ma (Rows _ L (no_step_of_reach Ra (K.lt.trans_le KL)) Ma) (fun _ m => Rows _ (m.trans L))
              (fun _ m => Earlier _ (m.trans L)) Ra _ K KL).standard
          exact pinned_weak_band hreg U M M.choose_spec.1 B B.low K KL R T RS SB Earlier
            (marked_fix_with_greatest_origin hreg U M RS Q B Max SB K T R (fun _ L => (Sm _ L).standard) Old) Lp
        exact (Q (fun a L => (C _ L).elim (fun w ⟨r,G⟩ => ⟨w,r,G.lt,G.reach⟩))).elim
      exact plain_weak_band hreg U M M.choose_spec.1 Q P K KL R T RS

include hreg in
theorem pivot_band_repair_from_rows
    {r p a₁ : Ω} (Pivot : SourcePivot d p a₁ r)
    (U : QuietObstruction q d t δ) (A : r < u) (B : u < a₁)
    (M : AnyMotion (o) d u) (K : u ⋖ k) (KL : k ≤ l) (R : Reach u l) (T : l ≤ t)
    (RS : SourceRow (o) d u t δ)
    (Rows : ∀ a < u, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (Earlier : EarlierSourceTests (o) d u t δ) :
    WeakBandPlans (o) d r u k l c t δ := by
  classical
  suffices H : ∀ u, r < u → u < a₁ → AnyMotion (o) d u → SourceRow (o) d u t δ →
      (∀ a < u, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ) →
      EarlierSourceTests (o) d u t δ → Reach u l →
      ∀ k, u ⋖ k → k ≤ l → WeakBandPlans (o) d r u k l c t δ by
    exact H _ A B M RS Rows Earlier R _ K KL
  intro u
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    intro A B M RS Rows Earlier R k K KL
    have SB : SourceRowsBefore (o) d u t δ := fun _ L M R => Rows _ L (no_step_of_reach R L) M
    have Smaller : ∀ z < c, RepairPlans (o) d u k l z t δ := fun z _ =>
      (weak_repair_from_rows hreg U M K KL R T RS Rows Earlier (c:=z)).standard
    have Lower : EarlierWeakBandPlans (o) d r u l c t δ := by
      intro a L h M Ra k K KL
      exact ih _ L h (L.trans B) M (Rows _ L (no_step_of_reach Ra (K.lt.trans_le KL)) M)
        (fun _ g => Rows _ (g.trans L)) (fun _ g => Earlier _ (g.trans L)) Ra _ K KL
    by_cases Q : ReachCofinal u u
    · exact cofinal_weak_band hreg U M A Q K KL R T RS SB Earlier
        (marked_fix_from_smaller_plans hreg U M RS SB K T R Smaller) Lower
    by_cases P : IncomingPin d u
    · obtain ⟨b,Pin⟩ := P
      rcases greatest_or_cofinal_origins hreg Pin with ⟨b,Pin,Max⟩|Cof
      · have Old : ∀ z < c, EarlierRepairPlans (o) d u l z t δ := by
          intro z _ a L Ma Ra k K KL
          exact (weak_repair_from_rows hreg U Ma K KL Ra T
            (Rows _ L (no_step_of_reach Ra (K.lt.trans_le KL)) Ma) (fun _ g => Rows _ (g.trans L))
            (fun _ g => Earlier _ (g.trans L)) (c:=z)).standard
        exact pinned_weak_band hreg U M A Pin (pivot_later_source hreg Pivot Pin A B)
          K KL R T RS SB Earlier
          (marked_fix_with_greatest_origin hreg U M RS Q Pin Max SB K T R Smaller Old) Lower
      exact (Q (fun a L => (Cof _ L).elim (fun w ⟨r,G⟩ => ⟨w,r,G.lt,G.reach⟩))).elim
    exact plain_weak_band hreg U M A Q P K KL R T RS

#print axioms weak_repair_from_rows
#print axioms pivot_band_repair_from_rows
end LogicUnity.CrossRepo.DotJointPinsReachLimitWeakBandRepair
