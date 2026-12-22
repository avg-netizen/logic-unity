import LogicUnity.CrossRepo.DotJointPinsReachLimitPlanBuild
import LogicUnity.CrossRepo.DotJointPinsReachLimitAncestorTail

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitPlanLower
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitAncestorTail DotJointPinsReachLimitPlan DotJointPinsReachLimitPlanBuild
open DotJointPinsReachLimitPlainRows
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {b d q t δ u k l c : Ω}

def EarlierRepairPlans (z d u l c t δ : Ω) :=
  ∀ a < u, AnyMotion z d a → Reach a l → ∀ p, a ⋖ p → p ≤ l →
    RepairPlans z d a p l c t δ

theorem cofinal_plan_from_lower (U : QuietObstruction q d t δ) (M : AnyMotion (o) d u)
    (Q : ReachCofinal u u) (K : u ⋖ k) (KL : k ≤ l) (R : Reach u l) (T : l ≤ t)
    (RS : SourceRow (o) d u t δ) (Rows : SourceRowsBefore (o) d u t δ)
    (Earlier : EarlierSourceTests (o) d u t δ)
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
  exact make_packet hreg U M K KL R T RS Rows Earlier Fix C (pu.trans K.le)
    (fun _ => C.needs_of_noncofinal NC) FL
    (fun _ m x => ((S.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m,x⟩))).trans G.le).trans P.le) LP

theorem pinned_plan_from_lower (U : QuietObstruction q d t δ) (M : AnyMotion (o) d u)
    (Pin : PinnedFrom d b u)
    (K : u ⋖ k) (KL : k ≤ l) (R : Reach u l) (T : l ≤ t)
    (RS : SourceRow (o) d u t δ) (Rows : SourceRowsBefore (o) d u t δ)
    (Earlier : EarlierSourceTests (o) d u t δ)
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
  exact make_packet hreg U M K KL R T RS Rows Earlier Fix (Compatible.origin hreg Pin) (pu.trans K.le)
    (fun _ => needs_of_proper_origin hreg Pin) FL (fun _ _ x => x.le.trans P.le) LP

theorem noncofinal_plain_plan (U : QuietObstruction q d t δ) (M : AnyMotion (o) d u)
    (NC : ¬ReachCofinal u u) (NP : ¬IncomingPin d u)
    (K : u ⋖ k) (KL : k ≤ l) (R : Reach u l) (T : l ≤ t)
    (RS : SourceRow (o) d u t δ) :
    RepairPlans (o) d u k l c t δ := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro F FL
  have du := M.choose_spec.1
  have D := (RS.plain hreg NP NC).restrict du.le R (T.trans_lt U.base.bound) T (.inr K)
    (QuietObstruction.safe_succ hreg U M K (KL.trans T))
  let G := F ∪ {o,d,u,k}
  let S : Finset Ω := {u}
  have FG : F ⊆ G := Finset.subset_union_left
  have oG : o ∈ G := by simp [G]
  have dG : d ∈ G := by simp [G]
  have uG : u ∈ G := by simp [G]
  have kG : k ∈ G := by simp [G]
  refine ⟨⟨G,S,FG,?_,?_,?_,?_⟩⟩
  · intro _ m
    obtain rfl := Finset.mem_singleton.mp m
    exact uG
  · intro z m
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with m|rfl|rfl|rfl|rfl
    exacts [.inl m,.inr (botElem_le hreg _),.inr (du.le.trans K.le),.inr K.le,.inr le_rfl]
  · intro _ m
    obtain rfl := Finset.mem_singleton.mp m
    exact ⟨Compatible.refl _ _,M⟩
  intro s f P fL Fd Fg _ _ n x y e On L
  obtain ⟨z,Z⟩ := exists_covBy_of_noMaxOrder l
  rcases le_or_gt (y n) k with h|h
  · have Y (i) (g : i ≤ n) : y i ≤ k := g.eq_or_lt.elim
      (fun z => (congrArg y z).le.trans h) (fun z => (e.shape.right _ _ z le_rfl).le.trans h)
    exact e.congr (fun _ g => (show restoreThrough k f _ = _ from
      if_pos ((e.shape.le _ g).trans (Y _ g))).symm)
      (fun _ g => (show restoreThrough k f _ = _ from if_pos (Y _ g)).symm)
  exact D.keep hreg U T e (fun _ m => ⟨FG (On _ m).1,FG (On _ m).2⟩) P oG dG uG kG
    (Fg _ (Finset.mem_singleton_self _)) (Fd.le.trans (du.le.trans K.le)) (FL _ (On _ le_rfl).2)
    (fL _ (FG (On _ le_rfl).2)) ((FL _ (On _ le_rfl).2).trans_lt Z.lt)
    (D.fix_below hreg U T z (fun _ h => Z.le_of_lt h))

#print axioms cofinal_plan_from_lower
#print axioms pinned_plan_from_lower
#print axioms noncofinal_plain_plan
end LogicUnity.CrossRepo.DotJointPinsReachLimitPlanLower
