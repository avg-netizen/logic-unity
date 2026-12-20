import LogicUnity.CrossRepo.JointPinsClosureOpenOutput

/-!
# Fixed pairs at an open successor

A failure to fix q under a fixed occurrence of p yields compression.
This would force an immediate row, whose entire earlier part is fixed.
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg


open JointPinsSuccInsertInduction (CanSlideUp)

include hreg in
theorem TerminalLift.pair (L : TerminalLift q p) (w : q ⋖ p)
    (A : CanSlideUp a p) (I : InputRigid (o) q) : PairAnchor q p := by
  classical
  refine ⟨w,?_⟩
  intro n x y e i j X Y F low
  have v := Y.symm.trans_lt (e.shape.right _ _ j le_rfl)
  by_contra R
  have C' : Compresses (Response n x y E E) (y n) q (y i) := by
    intro G U
    let B := insert q (insert p (G ∪ F))
    have Q : q ∈ B := by simp [B]
    have P : p ∈ B := by simp [B]
    have K : F ⊆ B := fun _ m => by simp [B,m]
    have T : G ⊆ B := fun _ m => by simp [B,m]
    obtain ⟨f,H⟩ := e.respond B (by
      intro z m
      simp only [B,Finset.mem_insert,Finset.mem_union] at m
      rcases m with rfl|rfl|m|m
      exacts [w.lt.trans v,v,U _ m,low _ m])
    have Z : f p = p := (congrArg f Y.symm).trans
      ((H.pin _ j.le (Y.symm ▸ P)).trans X)
    have V : f q < q := by
      refine (w.le_of_lt ((H.mono _ Q _ P w.lt).trans_eq Z)).lt_of_ne ?_
      intro g
      have M : PosCopy (x n) (x 0) B f := ⟨H.mono,H.fix,H.bound,H.keep⟩
      have J := M.restrict K
      exact R ⟨f,⟨J.mono,J.fix,fun _ h t => H.pin _ h (K t),J.bound,J.keep⟩,g⟩
    refine ⟨B,f,H,T,?_⟩
    intro z m h
    rcases (w.le_of_lt (h.trans_eq Y)).eq_or_lt with rfl|d
    · exact V
    exact (H.mono _ (T m) _ Q d).trans V
  have W := L.compress_immediate hreg w A I e j X C'
  obtain ⟨_,D⟩ := compressed_drop A w e j W X C'
  have Z := L.no_prior hreg w A I D j Y (by simpa [Y] using w.lt)
  have T := (e.shape.le _ le_rfl).eq_or_lt.resolve_right fun h =>
    W.2 (Y.trans_lt (X.symm.trans_lt (e.shape.left _ _ j le_rfl))) h
  refine R ⟨id,⟨fun _ _ _ _ h => h,fun _ _ _ => rfl,?_,fun _ m =>
    (low _ m).trans_eq T.symm,fun _ _ _ g _ => g⟩,rfl⟩
  intro k h m
  rcases lt_trichotomy k i with t|rfl|t
  · simpa [t.ne] using (Z _ t).symm
  · exact Y.trans X.symm
  exact (W.2 (e.shape.right _ _ t h) (low _ m)).elim

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.TerminalLift.pair
