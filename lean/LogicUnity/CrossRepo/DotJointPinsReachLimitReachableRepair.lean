import LogicUnity.CrossRepo.DotJointPinsReachLimitReachablePivot
namespace LogicUnity.CrossRepo.DotJointPinsReachLimitReachableRepair
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPlan DotJointPinsReachLimitPlanFixed DotJointPinsReachLimitPlanLower
open DotJointPinsReachLimitWeakBandRepair DotJointPinsReachLimitWeakBandLower
open DotJointPinsReachLimitPlainRows DotJointPinsReachLimitOriginOrder DotJointPinsReachLimitPivot
open DotJointPinsReachLimitPlanPinnedFix DotJointPinsReachLimitWeakBasePlan
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {b d p q r t δ j c u k l roof : Ω}

open DotJointPinsReachLimitReachablePivot
variable {x : Ω}

include hreg in
/-- For a repair horizon covering the actual input, every
recursive source remains in its ancestor graph. Exterior
past pins can be ignored throughout the finite repair. -/
theorem repair_from_reachable_pivot
    {base : Ω} (Pivot : ReachablePivot d p x base)
    (U : QuietObstruction q d t δ) (A : base < u) (B : u ≤ x) (XL : x ≤ l)
    (M : AnyMotion (o) d u) (K : u ⋖ k) (KL : k ≤ l) (R : Reach u l) (T : l ≤ t)
    (RS : SourceRow (o) d u t δ)
    (Rows : ∀ a < u, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (Earlier : EarlierSourceTests (o) d u t δ) :
    WeakBandPlans (o) d base u k l roof t δ := by
  classical
  suffices H : ∀ u, base < u → u ≤ x → AnyMotion (o) d u → SourceRow (o) d u t δ →
      (∀ a < u, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ) →
      EarlierSourceTests (o) d u t δ → Reach u l →
      ∀ k, u ⋖ k → k ≤ l → WeakBandPlans (o) d base u k l roof t δ by
    exact H _ A B M RS Rows Earlier R _ K KL
  intro u
  induction u using WellFoundedLT.induction with
  | ind u ih =>
    intro A B M RS Rows Earlier R k K KL
    have SB : SourceRowsBefore (o) d u t δ := fun _ L M R => Rows _ L (no_step_of_reach R L) M
    have Smaller : ∀ a < roof, RepairPlans (o) d u k l a t δ := fun a _ =>
      (weak_repair_from_rows hreg U M K KL R T RS Rows Earlier (c:=a)).standard
    have Lower : EarlierWeakBandPlans (o) d base u l roof t δ := by
      intro a L h M Ra k K KL
      exact ih _ L h (L.le.trans B) M (Rows _ L (no_step_of_reach Ra (K.lt.trans_le KL)) M)
        (fun _ g => Rows _ (g.trans L)) (fun _ g => Earlier _ (g.trans L)) Ra _ K KL
    by_cases Q : ReachCofinal u u
    · exact cofinal_weak_band hreg U M A Q K KL R T RS SB Earlier
        (marked_fix_from_smaller_plans hreg U M RS SB K T R Smaller) Lower
    by_cases P : IncomingPin d u
    · obtain ⟨b,Pin⟩ := P
      rcases greatest_or_cofinal_origins hreg Pin with ⟨b,Pin,Max⟩|Cof
      · have Old : ∀ a < roof, EarlierRepairPlans (o) d u l a t δ := by
          intro a _ w L Mw Rw k K KL
          exact (weak_repair_from_rows hreg U Mw K KL Rw T
            (Rows _ L (no_step_of_reach Rw (K.lt.trans_le KL)) Mw)
            (fun _ g => Rows _ (g.trans L)) (fun _ g => Earlier _ (g.trans L)) (c:=a)).standard
        exact pinned_weak_band hreg U M A Pin (reachable_pivot_origins_above hreg Pivot A (R.lower B XL) Pin)
          K KL R T RS SB Earlier
          (marked_fix_with_greatest_origin hreg U M RS Q Pin Max SB K T R Smaller Old) Lower
      exact (Q (fun a L => (Cof _ L).elim (fun w ⟨r,G⟩ => ⟨w,r,G.lt,G.reach⟩))).elim
    exact plain_weak_band hreg U M A Q P K KL R T RS

#print axioms repair_from_reachable_pivot
end LogicUnity.CrossRepo.DotJointPinsReachLimitReachableRepair
