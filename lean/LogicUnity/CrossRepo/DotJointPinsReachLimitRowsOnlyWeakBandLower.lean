import LogicUnity.CrossRepo.DotJointPinsReachLimitWeakBandLower
import LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyWeakBaseBuild
import LogicUnity.CrossRepo.DotJointPinsReachLimitWeakBaseBuild
import LogicUnity.CrossRepo.DotJointPinsReachLimitPlanBuild
import LogicUnity.CrossRepo.DotJointPinsReachLimitAncestorTail

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyWeakBandLower
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitAncestorTail DotJointPinsReachLimitPlan DotJointPinsReachLimitPlanBuild
open DotJointPinsReachLimitPlainRows
open DotJointPinsReachLimitPlanLower DotJointPinsReachLimitWeakBaseBuild DotJointPinsReachLimitWeakBasePlan
open DotJointPinsReachLimitWeakBandLower
open DotJointPinsReachLimitRowsOnlyWeakBaseBuild
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a₀ b d q t δ u k l c : Ω}

theorem cofinal_weak_band_from_rows (U : QuietObstruction q d t δ) (M : AnyMotion (o) d u) (AU : a₀ < u)
    (Q : ReachCofinal u u) (K : u ⋖ k) (KL : k ≤ l) (R : Reach u l) (T : l ≤ t)
    (RS : SourceRow (o) d u t δ) (Rows : SourceRowsBefore (o) d u t δ)
    (Fix : DotJointPinsReachLimitPlanBuild.MarkedFixAt (o) d u u k l c t δ)
    (Low : EarlierWeakBandPlans (o) d a₀ u l c t δ) :
    WeakBandPlans (o) d a₀ u k l c t δ := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro F FL
  let S := insert (max d a₀) (F.filter (· < u))
  have NE := Finset.insert_nonempty (max d a₀) (F.filter (· < u))
  have X : S.max' NE < u := (Finset.mem_insert.mp (S.max'_mem NE)).elim
    (fun e => e.trans_lt (max_lt M.choose_spec.1 AU)) (fun e => (Finset.mem_filter.mp e).2)
  have du := M.choose_spec.1
  obtain ⟨v,G,V,Rv,NC,All⟩ := compatible_child_cofinal hreg U ((reach_le R).trans T) M Q _ X
  have H := (S.le_max' _ (Finset.mem_insert_self _ _)).trans_lt G
  have dv := (le_max_left _ _).trans_lt H
  have av := (le_max_right _ _).trans_lt H
  have Mv := (ChainActive.before hreg (.inr M) Rv
    dv.le).resolve_left dv.ne'
  obtain ⟨p,P⟩ := exists_covBy_of_noMaxOrder v
  have pu := le_of_not_gt (P.2 V)
  obtain ⟨LP,LS⟩ := Low _ V av Mv (reach_trans Rv R) _ P (pu.trans (K.le.trans KL)) F FL
  let C : Compatible d v u := ⟨V.le,Rv,All⟩
  obtain ⟨P,PG⟩ := make_weak_packet_from_rows hreg U M K KL R T RS Rows Fix C (pu.trans K.le)
    (fun _ => C.needs_of_noncofinal NC) FL
    (fun _ m x => ((S.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m,x⟩))).trans G.le).trans P.le) LP
  exact ⟨P,fun _ m => (PG _ m).elim (fun E => E.symm ▸ AU) (LS _)⟩

theorem pinned_weak_band_from_rows (U : QuietObstruction q d t δ) (M : AnyMotion (o) d u) (AU : a₀ < u)
    (Pin : PinnedFrom d b u) (AB : a₀ < b)
    (K : u ⋖ k) (KL : k ≤ l) (R : Reach u l) (T : l ≤ t)
    (RS : SourceRow (o) d u t δ) (Rows : SourceRowsBefore (o) d u t δ)
    (Fix : DotJointPinsReachLimitPlanBuild.MarkedFixAt (o) d u b k l c t δ)
    (Low : EarlierWeakBandPlans (o) d a₀ u l c t δ) :
    WeakBandPlans (o) d a₀ u k l c t δ := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro F FL
  obtain ⟨p,P⟩ := exists_covBy_of_noMaxOrder b
  have pu := le_of_not_gt (P.2 Pin.lt)
  obtain ⟨LP,LS⟩ := Low _ Pin.lt AB (Pin.above hreg M) (reach_trans Pin.reach R) _ P
    (pu.trans (K.le.trans KL)) F FL
  obtain ⟨P,PG⟩ := make_weak_packet_from_rows hreg U M K KL R T RS Rows Fix (Compatible.origin hreg Pin) (pu.trans K.le)
    (fun _ => needs_of_proper_origin hreg Pin) FL (fun _ _ x => x.le.trans P.le) LP
  exact ⟨P,fun _ m => (PG _ m).elim (fun E => E.symm ▸ AU) (LS _)⟩

#print axioms cofinal_weak_band_from_rows
#print axioms pinned_weak_band_from_rows
end LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyWeakBandLower
