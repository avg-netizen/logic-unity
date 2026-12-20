import LogicUnity.CrossRepo.JointPinsClosureLayerCases

/-!
# Changing the prefix of a single finite movement

A motion to q with a stronger initial anchor also yields the
required finite source and source roof. The resulting two-pair
row can be preceded by any fixed prefix below its anchor.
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


variable {i : ℕ} {f g : Ω → Ω} {F : Finset Ω}

theorem MovingTail.two (T : MovingTail hreg q n x y i) (e : E n x y)
    (D : LongRigid (o) q) (M : Motion d (y n) q (y i)) :
    E 2 (triple d (x i) (x n)) (triple d (y i) (y n)) := by
  have v := (e.shape.left _ _ T.index le_rfl).trans_le (e.shape.le _ le_rfl)
  have W := raise_last M.2 (i:=1) (by decide) (by decide) T.step
    (D.2 _ T.source) v T.moves.le
  have K := tighten_last W (i:=1) (by decide) T.step
    (by rw [Function.update_self]; exact e.shape.left _ _ T.index le_rfl)
    (e.shape.le _ le_rfl)
  refine K.congr ?_ ?_ <;> intro r j <;> interval_cases r <;> simp [triple,cons]


theorem map_two (e : E 2 (triple d b a) (triple d p q))
    (H : PosCopy t c F f) (D : d ∈ F) (B : b ∈ F) (A : a ∈ F)
    (P : p ∈ F) (Q : q ∈ F) :
    E 2 (triple (f d) (f b) (f a)) (triple (f d) (f p) (f q)) := by
  have W := H.keep _ _ _ e (by
    intro i h
    interval_cases i
    exacts [⟨D,D⟩,⟨B,P⟩,⟨A,Q⟩])
  refine W.congr ?_ ?_ <;> intro i h <;> interval_cases i <;> rfl

theorem MovingTail.prefix (T : MovingTail hreg q n x y i)
    (l : 0 < i) (h : Shape n (g ∘ x) (g ∘ y))
    (L : ∀ j < i, g (x j) < d)
    (M : E 2 (triple d (g (x i)) (g (x n))) (triple d (g (y i)) (g (y n)))) :
    E n (g ∘ x) (g ∘ y) := by
  refine splice l T.index.le (fun _ j => congrArg _ (T.low _ j).1)
    (fun _ _ k t => h.left _ _ k (t.trans T.index).le) L ?_
  have v := T.last
  have b : n-i+1 = 2 := by omega
  rw [b]
  refine M.congr ?_ ?_ <;> intro r j <;> interval_cases r <;>
    simp [triple,cons,v]

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingTail.two
#print axioms LogicUnity.CrossRepo.JointPinsClosure.MovingTail.prefix
