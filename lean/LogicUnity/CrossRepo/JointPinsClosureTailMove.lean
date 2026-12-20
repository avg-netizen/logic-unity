import LogicUnity.CrossRepo.JointPinsClosureRootMap

/-!
# Restoring a moving finite row over a variable lower part

The free anchor may be chosen above the new lower prefix. The
restored finite entries then have exactly the same movement as
before the copy, independently of what happened below q.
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
variable {F : Finset Ω} {f : Ω → Ω} {r : Ω} {i : ℕ}

include hreg in
theorem RootMap.tail_move (B : RootMap q a r F f) (D : LongRigid (o) q)
    (A : CanSlideUp c p) (w : q ⋖ p)
    (e : E n x y) (M : On F n x y) (T : MovingTail hreg q n x y i) :
    E n (tailReset q f ∘ x) (tailReset q f ∘ y) := by
  classical
  have U := T.input.next T.step
  have V := U.lower (T.source.le.trans (e.shape.left _ _ T.index le_rfl).le)
    (e.shape.le _ le_rfl)
  rcases Nat.eq_zero_or_pos i with rfl|j
  · have G (t) (h : t ≤ n) : FiniteLayer q (x t) := by
      have l : x 0 ≤ x t := (Nat.zero_le t).eq_or_lt.elim
        (fun r => (congrArg x r).le) (fun r => (e.shape.left _ _ r h).le)
      exact V.lower (T.source.le.trans l) (h.eq_or_lt.elim
        (fun r => (congrArg x r).le) (fun r => (e.shape.left _ _ r le_rfl).le))
    refine e.congr (fun _ h => (tail_in (G _ h)).symm) ?_
    intro t h
    have l := (G t h).le.trans (e.shape.le _ h)
    exact (tail_in (U.lower l (h.eq_or_lt.elim
      (fun r => (congrArg y r).le) (fun r => (e.shape.right _ _ r le_rfl).le)))).symm
  have P := image_shape e.shape B.mono M
  obtain ⟨s,z⟩ : ∃ s, i = s+1 := Nat.exists_eq_succ_of_ne_zero j.ne'
  have l : s < i := by omega
  have k := (T.low _ l).2
  have L : tailReset q f (x s) < q := (tail_before k).trans_lt
    ((B.copy.mono _ (M _ (l.le.trans T.index.le)).1 _ B.root k).trans_eq B.fixed)
  obtain ⟨d,g,u,_⟩ := motion_cofinal hreg D.1 (D.2 _ T.input) T.bottom _ L
  have H := free_tail hreg D A w T.input _ T.step T.bottom d u
  refine T.prefix hreg j P (d:=d) ?_ ?_
  · intro t h
    rcases (show t ≤ s by omega).eq_or_lt with rfl|b
    · exact g
    exact (P.left _ _ b (l.le.trans T.index.le)).trans g
  simp only [tail_in U,tail_in V,tail_in T.input,tail_in T.source]
  exact T.two hreg e D H

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootMap.tail_move
