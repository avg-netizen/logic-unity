import LogicUnity.CrossRepo.JointPinsClosureCompressMotion

/-!
# A fixed successor pins its predecessor unless it admits a motion

If one finite test prevents fixing q in responses with the fixed
proper pair p, all those responses strictly lower q. The maximum
substitution then moves p to q. This criterion applies to rows
of any width and does not require recurrence or a level at q.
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
variable {i : ℕ} {F : Finset Ω}

include hreg in
theorem slide_anchor (A : CanSlideUp a p) (w : q ⋖ p)
    (D : ∀ c, ¬ Motion (o) c q p)
    (e : E n x y) (j : i < n) (X : x i = p) (Y : y i = p)
    (low : ∀ z ∈ F, z < y n) : ∃ f, Response n x y E E F f ∧ f q = q := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨c,s⟩ := exists_covBy_of_noMaxOrder p
  have v := Y.symm.trans_lt (e.shape.right _ _ j le_rfl)
  by_contra R
  apply D c
  rw [←Y]
  refine compress_motion hreg A w e j X (Y.symm ▸ s) ?_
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

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.slide_anchor
