import LogicUnity.CrossRepo.DotCrossRootCrossingOmegaIter
import LogicUnity.CrossRepo.RoadCrossRootJointProgram
set_option maxHeartbeats 1600000
namespace LogicUnity.CrossRepo.DotCrossRootCrossingOmega
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawRankCutCertificates
open RoadCrossRoot RoadCrossRoot.Calc RoadCrossRoot.Joint
open DotCrossRootCrossingCopy DotCrossRootLowBridge
open scoped Ordinal

theorem leaf_reaches {H : Pat} (h : Valid H) : Reaches (leaf H) H :=
  .call ⟨0,by rw [rawStep,leaf_case h];simp [leaf]⟩

theorem M_reaches {P Q : Pat} (cl : Raw.case P=.M) (m : M P=some Q) : Reaches P Q :=
  .call ⟨0,by rw [rawStep,cl];exact m⟩

theorem shadow_reaches {P : Pat} {k : ℕ} (f : Flat P k) {H : Pat}
    (h : Valid H) (sh : Stable H) : Reaches (shadow H P) H := by
  induction f with
  | root =>
    obtain ⟨cl,m⟩ := base_shadow_M h sh
    exact (M_reaches cl m).trans ((leaf_reaches (leaf_valid (leaf_valid h))).trans
      ((leaf_reaches (leaf_valid h)).trans (leaf_reaches h)))
  | @node P p k fp v s ih =>
    obtain ⟨cl,m⟩ := shadow_node_M h sh fp.valid fp.stable v
    exact (M_reaches cl m).trans ((leaf_reaches (shadow_valid h fp.valid)).trans ih)
  | @move P Q r k fq vp v s lo m c ih =>
    have cs : copied (shadow H (P++[r]))=some (shadow H Q) := by rw [shadow_copied h vp v lo,c];rfl
    exact (M_reaches (shadow_is_M h vp v cs) (M_of_stable_copy cs (shadow_stable h sh fq.valid fq.stable))).trans ih

theorem close_reaches {H : Pat} {k : ℕ} (f : Flat H k) : Reaches (close H) H :=
  (M_reaches (close_case f.valid) (close_M f.valid f.stable)).trans (shadow_reaches f f.valid f.stable)
theorem iter_reaches {H : Pat} {k : ℕ} (f : Flat H k) (n : ℕ) : Reaches (iter H n) H := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact (close_reaches (iter_flat f n)).trans ih

theorem crossingOmega_reaches {H : Pat} {k : ℕ} (f : Flat H k) : Reaches (crossingOmega H) H :=
  (Reaches.openAt (crossingOmega_case f.valid) (crossingOmega_child f.valid 0)).trans (iter_reaches f _)

theorem reach_low {P Q : Pat} (h : Reaches P Q) (l : Low P) : Low Q := by
  obtain ⟨x,r,lt⟩ := l
  obtain ⟨y,le,rr⟩ := rank_below_reaches r h
  exact ⟨y,rr,lt_of_le_of_lt le lt⟩

theorem close_ranked_iff {H : Pat} {k : ℕ} (f : Flat H k) : Ranked (close H) ↔ Ranked H :=
  ⟨fun r=>(close_reaches f).ranked r,fun ⟨_,r⟩=>⟨_,close_rank f r⟩⟩
theorem crossingOmega_ranked_iff {H : Pat} {k : ℕ} (f : Flat H k) : Ranked (crossingOmega H) ↔ Ranked H :=
  ⟨fun r=>(crossingOmega_reaches f).ranked r,fun ⟨_,r⟩=>⟨_,crossingOmega_rank f r⟩⟩

#print axioms shadow_reaches
#print axioms crossingOmega_ranked_iff
#print axioms close_ranked_iff
end LogicUnity.CrossRepo.DotCrossRootCrossingOmega
