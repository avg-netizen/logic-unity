import LogicUnity.CrossRepo.DotJointPinsReachLimitActualWindow
import LogicUnity.CrossRepo.DotJointPinsReachLimitWeakBandRepair

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitSiteFreeBand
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

def OriginBand (d p c r : Ω) :=
  p ≤ r ∧ r < c ∧ ∀ ⦃v b⦄, r < v → v < c → PinnedFrom d b v → r < b

include hreg in
/-- One can raise the floor of a pivot band to the pivot's
whole reach horizon, even when that endpoint is not itself
a past input. No proper origin can cross the new floor. -/
theorem origin_band_from_reach_horizon
    (P : SourcePivot d p c r) (R : IsGreatest {w | Reach r w} l) (L : l < c) :
    OriginBand d p c l := by
  have R' : Reach r l := R.1
  have rl := reach_le R'
  refine ⟨P.low.trans rl,L,?_⟩
  intro v b LV VC Pin
  apply lt_of_not_ge
  intro B
  have RB := pivot_later_source hreg P Pin (rl.trans_lt LV) VC
  exact LV.not_ge (R.2 (reach_trans (R'.lower RB.le B) Pin.reach))

theorem pivot_band_raise_floor (P : PivotBand d p c r δ) (R : r ≤ l) (L : l < c) :
    PivotBand d p c l δ :=
  ⟨P.low.trans R,L,fun D {_ _ _ _} e V s Lv VC M X => P.fixed D e V s (R.trans_lt Lv) VC M X⟩

include hreg in
/-- Band repair uses only the prohibition of origins crossing
its floor. The floor need not itself be a pinned site. -/
theorem repair_from_site_free_band
    {base : Ω} (Band : OriginBand d p c base)
    (U : QuietObstruction q d t δ) (A : base < u) (B : u < c)
    (M : AnyMotion (o) d u) (K : u ⋖ k) (KL : k ≤ l) (R : Reach u l) (T : l ≤ t)
    (RS : SourceRow (o) d u t δ)
    (Rows : ∀ a < u, ¬Step a → AnyMotion (o) d a → SourceRow (o) d a t δ)
    (Earlier : EarlierSourceTests (o) d u t δ) :
    WeakBandPlans (o) d base u k l roof t δ := by
  classical
  suffices H : ∀ u, base < u → u < c → AnyMotion (o) d u → SourceRow (o) d u t δ →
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
      exact ih _ L h (L.trans B) M (Rows _ L (no_step_of_reach Ra (K.lt.trans_le KL)) M)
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
        exact pinned_weak_band hreg U M A Pin (Band.2.2 A B Pin)
          K KL R T RS SB Earlier
          (marked_fix_with_greatest_origin hreg U M RS Q Pin Max SB K T R Smaller Old) Lower
      exact (Q (fun a L => (Cof _ L).elim (fun w ⟨r,G⟩ => ⟨w,r,G.lt,G.reach⟩))).elim
    exact plain_weak_band hreg U M A Q P K KL R T RS

#print axioms origin_band_from_reach_horizon
#print axioms pivot_band_raise_floor
#print axioms repair_from_site_free_band
end LogicUnity.CrossRepo.DotJointPinsReachLimitSiteFreeBand
