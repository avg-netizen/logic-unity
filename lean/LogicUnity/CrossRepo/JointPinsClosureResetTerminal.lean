import LogicUnity.CrossRepo.JointPinsClosureNextCompress

/-!
# A terminal successor can always be restored

A proper pair with source q either fixes q, excluding the terminal
movement, or remains immediately before the roof after copying.
With all proper sources below q use the predecessor compression.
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


open JointPinsFiniteGapRigidity
variable {F : Finset Ω} {f : Ω → Ω}

include hreg in
theorem reset_terminal_source (I : InputRigid (o) q) (w : q ⋖ x n)
    (e : E n x y) (l : x n < y n)
    (H : PosCopy a b F f) (M : On F n x y) (D : ClosePred F)
    (Q : q ∈ F) (Z : f q = q) :
    E n (Function.update (f ∘ x) n (x n)) (f ∘ y) := by
  have K := H.keep _ _ _ e M
  have U := le_of_not_gt (w.2 (Z.ge.trans_lt (H.mono _ Q _ (M _ le_rfl).2 (w.lt.trans l))))
  by_cases L : ∀ i < n, x i < q
  · rcases next_terminal_cases hreg e w l I L with V|⟨r,h,s,j,N⟩
    · exact restore_compressed_end e w.lt V H M Q Z U
    exact restore_pinned_end hreg I w.lt j h N H M Q (D _ (M _ le_rfl).2 _ s) Z U
  push Not at L
  obtain ⟨i,j,g⟩ := L
  have X := le_antisymm (w.le_of_lt (e.shape.left _ _ j le_rfl)) g
  have h := (e.shape.le _ j.le).eq_or_lt.resolve_left fun k =>
    finite_end_unmarked e l (iterSucc_one.mpr w) (anchor_mark e j X (k.symm.trans X))
  have t : (f ∘ x) i = q := (congrArg f X).trans Z
  have R : Reach q ((f ∘ x) i) := by rw [t];exact JointPinsCoreHardWalls.reach_refl _
  have r := H.mono _ (M _ j.le).1 _ (M _ j.le).2 h
  have v := (finite_motion hreg K j r I R (iterSucc_zero.mpr t.symm)).1
  exact tighten_last K j v (t.trans_lt w.lt) U

open JointPinsSuccInsertInduction (CanSlideUp)

include hreg in
theorem reset_equal_end (A : CanSlideUp c p) (w : q ⋖ p) (I : InputRigid (o) q)
    (e : E n x y) (X : x n = p) (Y : y n = p)
    (H : PosCopy a b F f) (M : On F n x y)
    (Q : q ∈ F) (P : p ∈ F) (Z : f q = q) :
    E n (Function.update f p p ∘ x) (Function.update f p p ∘ y) := by
  have O := update_order w H.mono Q P Z
  by_cases T : ∃ i < n, x i < y i
  · have L := slide_compress A w e X Y (fun _ h => slide_low hreg A w I e Y T h) T
    have U : p ≤ f (y n) := by
      rw [Y]
      exact le_of_not_gt (w.2 (Z.ge.trans_lt (H.mono _ Q _ P w.lt)))
    have K := restore_compressed_end e (w.lt.trans_eq X.symm) L H M Q Z (X.le.trans U)
    have W := K.weaken le_rfl ((Function.update_self n (x n) (f ∘ x)).le.trans X.le)
      U (by
        intro i h
        have k := w.le_of_lt ((e.shape.right _ _ h le_rfl).trans_eq Y)
        rcases k.eq_or_lt with r|r
        · exact ((congrArg f r).trans Z).trans_lt w.lt
        exact (H.mono _ (M _ h.le).2 _ Q r).trans (Z.trans_lt w.lt)) (.inr rfl)
    rw [Function.update_eq_self] at W
    refine W.congr ?_ ?_ <;> intro i h <;> rcases h.eq_or_lt with rfl|h
    · simp [X]
    · simp [h.ne,((e.shape.left _ _ h le_rfl).trans_eq X).ne]
    · simp [Y]
    simp [h.ne,((e.shape.right _ _ h le_rfl).trans_eq Y).ne]
  have U := image_shape e.shape O M
  refine (E.refl U.left).congr (fun _ _ => rfl) ?_
  intro i h
  rcases h.eq_or_lt with rfl|h
  · simp [X,Y]
  exact congrArg _ ((e.shape.le _ h.le).eq_or_lt.resolve_right fun k => T ⟨_,h,k⟩)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.reset_terminal_source
#print axioms LogicUnity.CrossRepo.JointPinsClosure.reset_equal_end
