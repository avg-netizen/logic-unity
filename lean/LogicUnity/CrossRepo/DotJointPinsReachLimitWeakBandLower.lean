import LogicUnity.CrossRepo.DotJointPinsReachLimitWeakBaseBuild
import LogicUnity.CrossRepo.DotJointPinsReachLimitPlanBuild
import LogicUnity.CrossRepo.DotJointPinsReachLimitAncestorTail

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitWeakBandLower
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitAncestorTail DotJointPinsReachLimitPlan DotJointPinsReachLimitPlanBuild
open DotJointPinsReachLimitPlainRows
open DotJointPinsReachLimitPlanLower DotJointPinsReachLimitWeakBaseBuild DotJointPinsReachLimitWeakBasePlan
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {a₀ b d q t δ u k l c : Ω}

def WeakBandPlans (z d a₀ u k l c t δ : Ω) :=
  ∀ F : Finset Ω, (∀ a ∈ F, a ≤ l) →
    ∃ P : WeakRepairPacket z d u k l c t δ F, ∀ a ∈ P.guard, a₀ < a

def EarlierWeakBandPlans (z d a₀ u l c t δ : Ω) :=
  ∀ v < u, a₀ < v → AnyMotion z d v → Reach v l → ∀ k, v ⋖ k → k ≤ l →
    WeakBandPlans z d a₀ v k l c t δ

theorem WeakBandPlans.standard {z d a₀ u k l c t δ : Ω}
    (Q : WeakBandPlans z d a₀ u k l c t δ) : RepairPlans z d u k l c t δ :=
  fun F L => (Q F L).elim (fun P _ => ⟨P.toStandard⟩)

theorem cofinal_weak_band (U : QuietObstruction q d t δ) (M : AnyMotion (o) d u) (AU : a₀ < u)
    (Q : ReachCofinal u u) (K : u ⋖ k) (KL : k ≤ l) (R : Reach u l) (T : l ≤ t)
    (RS : SourceRow (o) d u t δ) (Rows : SourceRowsBefore (o) d u t δ)
    (Earlier : EarlierSourceTests (o) d u t δ)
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
  obtain ⟨P,PG⟩ := make_weak_packet hreg U M K KL R T RS Rows Earlier Fix C (pu.trans K.le)
    (fun _ => C.needs_of_noncofinal NC) FL
    (fun _ m x => ((S.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨m,x⟩))).trans G.le).trans P.le) LP
  exact ⟨P,fun _ m => (PG _ m).elim (fun E => E.symm ▸ AU) (LS _)⟩

theorem pinned_weak_band (U : QuietObstruction q d t δ) (M : AnyMotion (o) d u) (AU : a₀ < u)
    (Pin : PinnedFrom d b u) (AB : a₀ < b)
    (K : u ⋖ k) (KL : k ≤ l) (R : Reach u l) (T : l ≤ t)
    (RS : SourceRow (o) d u t δ) (Rows : SourceRowsBefore (o) d u t δ)
    (Earlier : EarlierSourceTests (o) d u t δ)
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
  obtain ⟨P,PG⟩ := make_weak_packet hreg U M K KL R T RS Rows Earlier Fix (Compatible.origin hreg Pin) (pu.trans K.le)
    (fun _ => needs_of_proper_origin hreg Pin) FL (fun _ _ x => x.le.trans P.le) LP
  exact ⟨P,fun _ m => (PG _ m).elim (fun E => E.symm ▸ AU) (LS _)⟩

theorem plain_weak_band (U : QuietObstruction q d t δ) (M : AnyMotion (o) d u) (AU : a₀ < u)
    (NC : ¬ReachCofinal u u) (NP : ¬IncomingPin d u)
    (K : u ⋖ k) (KL : k ≤ l) (R : Reach u l) (T : l ≤ t)
    (RS : SourceRow (o) d u t δ) :
    WeakBandPlans (o) d a₀ u k l c t δ := by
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
  refine ⟨⟨G,S,FG,?_,?_,?_,?_⟩,fun _ m => (Finset.mem_singleton.mp m).symm ▸ AU⟩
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
    (Fg _ (Finset.mem_singleton_self _)) (Fd.trans (du.le.trans K.le)) (FL _ (On _ le_rfl).2)
    (fL _ (FG (On _ le_rfl).2)) ((FL _ (On _ le_rfl).2).trans_lt Z.lt)
    (D.fix_below hreg U T z (fun _ h => Z.le_of_lt h))

#print axioms cofinal_weak_band
#print axioms pinned_weak_band
#print axioms plain_weak_band
end LogicUnity.CrossRepo.DotJointPinsReachLimitWeakBandLower
