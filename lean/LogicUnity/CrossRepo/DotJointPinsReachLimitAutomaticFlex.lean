import LogicUnity.CrossRepo.DotJointPinsReachLimitShortHorizonFlex
import LogicUnity.CrossRepo.DotJointPinsReachLimitPastStabilizes

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitAutomaticFlex
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitIntrinsicFlex DotJointPinsReachLimitPastStabilizes
open DotJointPinsReachLimitPivot DotJointPinsReachLimitStampFrontier
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a b c d k q r t δ j : Ω}

include hreg in
/-- At a reach-cofinal root with a genuine incoming pin, every
late source reaching the root is itself an earlier non-step
target of that pin. No input-cofinality premise is needed. -/
theorem reachable_cofinal_root_has_all_limit_inputs
    (Q : ReachCofinal a a) (P : PinnedFrom d b a) :
    LimitInputs b a := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  refine ⟨P.lt,?_⟩
  intro z L
  obtain ⟨v,G,V,R⟩ := Q _ (max_lt L P.lt)
  have B := (le_max_right _ _).trans_lt G
  have Pin := P.trim hreg B R
  exact ⟨v,Pin.pin.choose,(le_max_left _ _).trans_lt G,V,B,no_step_of_reach R V,Pin.pin.choose_spec⟩

include hreg in
/-- Every universal short fixed-origin stamp is intrinsically
false at the reach-cofinal pinned source in the interior branch,
once the earlier source-row hypotheses are met. -/
theorem cofinal_pinned_source_has_no_fixed_stamp
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d a) (B : a < t)
    (Earlier : EarlierSourceTests (o) d c t δ) (Ac : a < c)
    (Rows : ∀ z < a, ¬Step z → AnyMotion (o) d z → SourceRow (o) d z t δ)
    (K : a ⋖ k) (Q : ReachCofinal a a) (Pin : PinnedFrom d b a) :
    ¬PinStamp b a k :=
  flexible_site_has_no_origin_stamp hreg U M B Earlier Ac Rows K
    (fun _ => reachable_cofinal_root_has_all_limit_inputs hreg Q) Pin

include hreg in
/-- The non-reach-cofinal alternative to a flexible limit has
genuinely earlier active horizons cofinal below the site. All
actual origins of the site lie below one fixed cutoff. -/
theorem noncofinal_flexible_site_has_earlier_horizons
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d b) (B : a ≤ t)
    (N : ¬ReachCofinal a a) (Pin : PinnedFrom d b a) (L : LimitInputs b a) :
    ∃ cut < a, (∀ z, cut < z → z < a → ¬Reach z a) ∧
      (∀ z, PinnedFrom d z a → z ≤ cut) ∧
      ∀ z < a, ∃ v l, z < v ∧ cut < v ∧ v < l ∧ l < a ∧
        PinnedFrom d b v ∧ ¬Step v ∧ IsGreatest {w | Reach v w} l := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  unfold ReachCofinal at N
  push Not at N
  obtain ⟨cut,CA,Cut⟩ := N
  refine ⟨cut,CA,Cut,fun z P => le_of_not_gt (fun H => Cut _ H P.lt P.reach),?_⟩
  intro z Z
  obtain ⟨v,k,G,Va,Bv,Nv,P⟩ := L.near _ (max_lt Z CA)
  have cutv := (le_max_right _ _).trans_lt G
  have Active := P.active hreg M Bv
  have Room (u) (R : Reach v u) := U.base.top.2
    (reach_trans (Reach.lower U.base.top.1 (U.limit.1.trans Active.choose_spec.1).le
      (Va.le.trans B)) R)
  obtain ⟨l,T⟩ := bounded_reach_top Room
  have La := lt_of_not_ge fun H => Cut _ cutv Va ((show Reach v l from T.1).lower Va.le H)
  obtain ⟨h,U'⟩ := exists_covBy_of_noMaxOrder v
  have W := QuietObstruction.next hreg U Active (Va.le.trans B) Nv U'
  exact ⟨v,l,(le_max_left _ _).trans_lt G,cutv,U'.lt.trans_le (T.2 W),La,
    ⟨M.choose_spec.1,Bv,_,P⟩,Nv,T⟩

#print axioms reachable_cofinal_root_has_all_limit_inputs
#print axioms cofinal_pinned_source_has_no_fixed_stamp
#print axioms noncofinal_flexible_site_has_earlier_horizons
end LogicUnity.CrossRepo.DotJointPinsReachLimitAutomaticFlex
