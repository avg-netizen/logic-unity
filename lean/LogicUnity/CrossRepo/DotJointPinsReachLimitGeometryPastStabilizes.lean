import LogicUnity.CrossRepo.DotJointPinsReachLimitPastStabilizes
import LogicUnity.CrossRepo.DotJointPinsReachLimitEarlyGeometry
import LogicUnity.CrossRepo.DotJointPinsReachLimitEssentialFlex
import LogicUnity.CrossRepo.DotJointPinsReachLimitCommonInput

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryPastStabilizes
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitClosure DotJointPinsReachLimitPivot DotJointPinsReachLimitOrigins DotJointPinsReachLimitCommonInput
open DotJointPinsReachLimitPastStabilizes
open DotJointPinsReachLimitEarlyGeometry
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a b c d p q t δ j k : Ω}

include hreg in
/-- Individual live pin families are right-closed inside an
earlier-source window, by testing the successor ceiling rather
than trying to take a last target strictly inside the limit. -/
theorem cofinal_past_pin_targets_close_geometry
    (U : QuietObstruction q d t δ) (J : EarlierSourceGeometry (o) d j t δ)
    (B : j ≤ t) (A : a < j) (M : AnyMotion (o) d b)
    (Cof : ∀ z < a, ∃ u, z < u ∧ u < a ∧ PinnedFrom d b u)
    (BA : b < a) : PinnedFrom d b a := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder a
  have KJ := le_of_not_gt (K.2 A)
  obtain ⟨u,_,UA,P⟩ := Cof _ BA
  have Last := pin_family_last_succ_geometry hreg U J B M K KJ
  obtain ⟨v,l,BV,VK,Q,Most⟩ := Last _ _ P.lt (UA.trans K.lt) P.pin.choose_spec
  have VA := K.le_of_lt VK
  rcases VA.eq_or_lt with rfl|VA
  · exact ⟨M.choose_spec.1,BV,_,Q⟩
  obtain ⟨w,VW,WA,W⟩ := Cof v VA
  exact (VW.not_ge (Most _ _ W.lt (WA.trans K.lt) W.pin.choose_spec)).elim

include hreg in
/-- The upper envelope of past origins stabilizes before the
limit site. Even when the offending past origins vary with the
target, the least such source would survive cofinally and thus
be an origin at the limit itself. -/
theorem eventually_no_larger_past_origin_geometry
    (U : QuietObstruction q d t δ) (J : EarlierSourceGeometry (o) d j t δ)
    (B : j ≤ t) (A : a < j) (PA : p < a)
    (M : ChainActive (o) d p) (BP : b ≤ p)
    (Max : ∀ z ≤ p, PinnedFrom d z a → z ≤ b) :
    ∃ u < a, ∀ v, u < v → v < a → ∀ z ≤ p, PinnedFrom d z v → z ≤ b := by
  classical
  by_contra Fail
  push Not at Fail
  obtain ⟨v,PV,VA,z,ZP,Pv,Zb⟩ := Fail _ PA
  let Bad := {z | b < z ∧ z ≤ p ∧ ∃ v, p < v ∧ v < a ∧ PinnedFrom d z v}
  obtain ⟨z,⟨bz,zp,v,pv,va,Pv⟩,Least⟩ :=
    (@wellFounded_lt Ω _ _).has_min Bad ⟨z,Zb,ZP,v,PV,VA,Pv⟩
  have Small (w : Ω) (W : w < a) : ∃ s, w < s ∧ s < a ∧ PinnedFrom d z s := by
    obtain ⟨s,L,SA,y,yp,Q,by'⟩ := Fail _ (max_lt W va)
    have PZ := pv.trans ((le_max_right _ _).trans_lt L)
    have zy := le_of_not_gt (Least _ ⟨by',yp,s,PZ,SA,Q⟩)
    exact ⟨s,(le_max_left _ _).trans_lt L,SA,source_tail hreg Pv Q
      (yp.trans_lt pv) ((le_max_right _ _).trans L.le) zy⟩
  have Mz := Pv.start hreg M zp pv.le
  exact bz.not_ge (Max _ zp (cofinal_past_pin_targets_close_geometry hreg U J B A Mz Small (zp.trans_lt PA)))


#print axioms cofinal_past_pin_targets_close_geometry
#print axioms eventually_no_larger_past_origin_geometry
end LogicUnity.CrossRepo.DotJointPinsReachLimitGeometryPastStabilizes
