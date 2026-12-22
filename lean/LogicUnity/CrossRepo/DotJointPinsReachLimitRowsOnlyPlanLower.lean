import LogicUnity.CrossRepo.DotJointPinsReachLimitPlanLower
import LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyPlanBuild
import LogicUnity.CrossRepo.DotJointPinsReachLimitPlanBuild
import LogicUnity.CrossRepo.DotJointPinsReachLimitAncestorTail

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyPlanLower
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitAncestorTail DotJointPinsReachLimitPlan DotJointPinsReachLimitPlanBuild
open DotJointPinsReachLimitPlainRows
open DotJointPinsReachLimitPlanLower
open DotJointPinsReachLimitRowsOnlyPlanBuild
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {b d q t δ u k l c : Ω}

theorem cofinal_plan_from_rows (U : QuietObstruction q d t δ) (M : AnyMotion (o) d u)
    (Q : ReachCofinal u u) (K : u ⋖ k) (KL : k ≤ l) (R : Reach u l) (T : l ≤ t)
    (RS : SourceRow (o) d u t δ) (Rows : SourceRowsBefore (o) d u t δ)
    (Fix : MarkedFixAt (o) d u u k l c t δ)
    (Low : EarlierRepairPlans (o) d u l c t δ) :
    RepairPlans (o) d u k l c t δ := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro F FL
  let S := insert d (F.filter (· < u))
  have NE := Finset.insert_nonempty d (F.filter (· < u))
  have X : S.max' NE < u := (Finset.mem_insert.mp (S.max'_mem NE)).elim
    (fun e => e.trans_lt M.choose_spec.1) (fun e => (Finset.mem_filter.mp e).2)
  have du := M.choose_spec.1
  obtain ⟨v,G,V,Rv,NC,All⟩ := compatible_child_cofinal hreg U ((reach_le R).trans T) M Q _ X
  have Mv := (ChainActive.before hreg (.inr M) Rv
    ((S.le_max' _ (Finset.mem_insert_self _ _)).trans G.le)).resolve_left
    ((S.le_max' _ (Finset.mem_insert_self _ _)).trans_lt G).ne'
  obtain ⟨p,P⟩ := exists_covBy_of_noMaxOrder v
  have pu := le_of_not_gt (P.2 V)
  obtain ⟨LP⟩ := Low _ V Mv (reach_trans Rv R) _ P (pu.trans (K.le.trans KL)) F FL
  let C : Compatible d v u := ⟨V.le,Rv,All⟩
  exact make_packet_from_rows hreg U M K KL R T RS Rows Fix C (pu.trans K.le)
    (fun _ => C.needs_of_noncofinal NC) FL
    (fun _ m x => ((S.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m,x⟩))).trans G.le).trans P.le) LP

theorem pinned_plan_from_rows (U : QuietObstruction q d t δ) (M : AnyMotion (o) d u)
    (Pin : PinnedFrom d b u)
    (K : u ⋖ k) (KL : k ≤ l) (R : Reach u l) (T : l ≤ t)
    (RS : SourceRow (o) d u t δ) (Rows : SourceRowsBefore (o) d u t δ)
    (Fix : MarkedFixAt (o) d u b k l c t δ)
    (Low : EarlierRepairPlans (o) d u l c t δ) :
    RepairPlans (o) d u k l c t δ := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro F FL
  obtain ⟨p,P⟩ := exists_covBy_of_noMaxOrder b
  have pu := le_of_not_gt (P.2 Pin.lt)
  obtain ⟨LP⟩ := Low _ Pin.lt (Pin.above hreg M) (reach_trans Pin.reach R) _ P
    (pu.trans (K.le.trans KL)) F FL
  exact make_packet_from_rows hreg U M K KL R T RS Rows Fix (Compatible.origin hreg Pin) (pu.trans K.le)
    (fun _ => needs_of_proper_origin hreg Pin) FL (fun _ _ x => x.le.trans P.le) LP

#print axioms cofinal_plan_from_rows
#print axioms pinned_plan_from_rows
end LogicUnity.CrossRepo.DotJointPinsReachLimitRowsOnlyPlanLower
