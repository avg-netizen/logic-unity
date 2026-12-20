import LogicUnity.CrossRepo.JointPinsClosureTightenLast

/-!
# Restoring a terminal source after a positive copy

If its proper sources are below q, the terminal source can be
restored whenever the copied roof is high enough. One extra input
immediately before the roof may need to be included in the copy.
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
open JointPinsSuccInsertInduction (insertAt insertAt_lt insertAt_self insertAt_gt E_dropAt
  dropAt dropAt_lt dropAt_ge)
variable {F : Finset Ω} {f : Ω → Ω} {v : Ω}

include hreg in
theorem restore_pinned_end (I : InputRigid (o) q)
    (k : q < x n) (j : 0 < n) (u : q < b)
    (D : E (n+1) (insertAt n q x) (insertAt n b y))
    (H : PosCopy a v F f) (M : On F n x y) (Q : q ∈ F) (B : b ∈ F)
    (Z : f q = q) (s : x n ≤ f (y n)) :
    E n (Function.update (f ∘ x) n (x n)) (f ∘ y) := by
  have r := Nat.lt_succ_self n
  let X := f ∘ insertAt n q x
  let Y := f ∘ insertAt n b y
  have W : E (n+1) X Y := H.keep _ _ _ D (by
    intro i h
    rcases h.eq_or_lt with rfl|h
    · rw [insertAt_gt r,insertAt_gt r]
      exact M _ le_rfl
    rcases (Nat.le_of_lt_succ h).eq_or_lt with rfl|h
    · rw [insertAt_self,insertAt_self]
      exact ⟨Q,B⟩
    rw [insertAt_lt h,insertAt_lt h]
    exact M _ h.le)
  have P : X n = q := by simp [X,Z]
  have U : Y n = f b := by simp [Y]
  have A : Y (n+1) = f (y n) := by simp [Y]
  have g := P.trans_lt (Z.ge.trans_lt ((H.mono _ Q _ B u).trans_eq U.symm))
  have R : Reach q (X n) := by rw [P]; exact JointPinsCoreHardWalls.reach_refl _
  have w := (finite_motion hreg W r g I R (iterSucc_zero.mpr P.symm)).1
  have L := tighten_last W r w (P.trans_lt k) (s.trans_eq A.symm)
  have K := E_dropAt L j le_rfl
  refine K.congr ?_ ?_ <;> intro i h <;> rcases h.eq_or_lt with rfl|h
  · rw [dropAt_ge le_rfl,Function.update_self,Function.update_self]
  · rw [dropAt_lt h,Function.update_of_ne (h.trans r).ne,Function.update_of_ne h.ne]
    simp [X,insertAt_lt h]
  · rw [dropAt_ge le_rfl]
    exact A
  rw [dropAt_lt h]
  simp [Y,insertAt_lt h]

include hreg in
theorem restore_end (e : E n x y) (k : q < x n) (g : x n < y n)
    (I : InputRigid (o) q) (R : Reach q (x n)) (U : IterSucc m q (x n))
    (L : ∀ i < n, x i < q) (H : PosCopy a v F f)
    (M : On F n x y) (Q : q ∈ F) (Z : f q = q) (s : x n ≤ f (y n))
    (B : ∀ b, b ⋖ y n → b ∈ F) :
    E n (Function.update (f ∘ x) n (x n)) (f ∘ y) := by
  rcases terminal_cases hreg e k g I R U L with V|⟨b,u,w,j,D⟩
  · exact restore_compressed_end e k V H M Q Z s
  exact restore_pinned_end hreg I k j u D H M Q (B _ w) Z s

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.restore_end
