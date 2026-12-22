import LogicUnity.CrossRepo.DotJointPinsReachLimitAnchorHorizon
import LogicUnity.CrossRepo.DotJointPinsReachLimitWeakBandRepair

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitAnchorTools
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open JointPinsClosureClusterSite JointPinsRoom JointPinsFiniteGapRigidity JointPinsSlidingDichotomy
open DotJointPinsReachLimitPlainRows DotJointPinsReachLimitNormalizeStop
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "o" => botElem hreg
variable {d r j q t δ v l : Ω}

theorem simultaneous_anchors_before (S : Finset Ω)
    (H : ∀ a ∈ S, AnchoredBefore d r a j) :
    ∃ A : Finset Ω, (∀ z ∈ A, z < j) ∧ ∀ ⦃G s f⦄,
      A ⊆ G → PosCopy s d G f → f d ≤ r → r ≤ f r → ∀ a ∈ S, a ≤ f a := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,by simp,fun {_ _ _} _ _ _ _ => by simp⟩
  | @insert a S _ ih =>
    obtain ⟨A,AL,AT⟩ := ih (fun _ m => H _ (Finset.mem_insert_of_mem m))
    obtain ⟨b,bj,B,BL,BT⟩ := H _ (Finset.mem_insert_self _ _)
    refine ⟨A ∪ B,(fun _ m => (Finset.mem_union.mp m).elim (AL _) (fun m => (BL _ m).trans_lt bj)),?_⟩
    intro G s f I P Fd Fr z m
    rcases Finset.mem_insert.mp m with rfl|m
    · exact BT (Finset.subset_union_right.trans I) P Fd Fr
    exact AT (Finset.subset_union_left.trans I) P Fd Fr _ m

include hreg in
theorem normalize_bottom_of_anchor_copy
    {F : Finset Ω} {s : Ω} {f : Ω → Ω}
    (U : QuietObstruction q d t δ) (M : AnyMotion (o) d v) (V : v ≤ l)
    (T : l ≤ t) (R : Reach (f d) v) (D : f d < v)
    (Rows : SourceRowsBefore (o) d v t δ)
    (P : PosCopy s d F f) (O : o ∈ F) (DF : d ∈ F)
    (L : ∀ z ∈ F, z ≤ l) (FL : ∀ z ∈ F, f z ≤ l) :
    ∃ g, PosCopy s d F g ∧ g d ≤ d ∧
      (∀ z ∈ F, g z ≤ l) ∧ (∀ z, d < z → g z = f z) := by
  classical
  rcases le_or_gt (f d) d with q|q
  · exact ⟨f,P,q,FL,fun _ _ => rfl⟩
  have M' := (ChainActive.before hreg (.inr M) R q.le).resolve_left q.ne'
  have Norm := normalize_stop_base hreg U
    ((U.limit.reach hreg U.lt.le).2.lower (M.choose_spec.1.le.trans V) T)
    T P O DF L FL M' (Rows D M' R)
  refine ⟨restoreThrough d f,Norm,(if_pos le_rfl : restoreThrough d f d = d).le,?_,
    fun _ L => if_neg L.not_ge⟩
  intro z m
  unfold restoreThrough
  split
  exacts [L _ m,FL _ m]

#print axioms simultaneous_anchors_before
#print axioms normalize_bottom_of_anchor_copy
end LogicUnity.CrossRepo.DotJointPinsReachLimitAnchorTools
