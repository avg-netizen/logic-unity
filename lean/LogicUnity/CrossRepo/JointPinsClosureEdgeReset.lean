import LogicUnity.CrossRepo.JointPinsClosurePairProper

/-!
# Reducing a failed successor to an incident proper movement

The reset of the successor can fail on a positive row only when
a proper pair moves into or out of the point, or the point itself
can move to its predecessor. Terminal occurrences alone do not
obstruct the reset.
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

def EdgeReset (q p : Ω) :=
  ∀ a b (F : Finset Ω) f, PosCopy a b F f → ClosePred F →
    q ∈ F → p ∈ F → f q = q →
    ∀ n (x y : ℕ → Ω), E n x y → On F n x y →
      ∀ i < n, x i < y i → (x i = p ∨ y i = p) →
        E n (Function.update f p p ∘ x) (Function.update f p p ∘ y)

include hreg in
theorem reset_of_edges (A : CanSlideUp c p) (w : q ⋖ p)
    (I : InputRigid (o) q) (N : ∀ c, ¬ Motion (o) c q p)
    (D : EdgeReset q p) (a : Ω) : ClosedReset q p a := by
  classical
  have B : PairAnchor q p := ⟨w,fun _ _ _ e _ j k l _ =>
    slide_anchor hreg A w N e j k l⟩
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    intro r F f H C' Q P Z
    have O := update_order w H.mono Q P Z
    have g := le_of_not_gt (w.2 (Z.ge.trans_lt (H.mono _ Q _ P w.lt)))
    refine ⟨O,?_,?_,?_⟩
    · intro z m h
      by_cases t : z = p
      · simp [t]
      exact (Function.update_of_ne t _ _).trans (H.fix _ m h)
    · intro z m
      by_cases t : z = p
      · rw [t,Function.update_self]
        exact g.trans_lt (H.bound _ P)
      rw [Function.update_of_ne t]
      exact H.bound _ m
    intro n x y e M
    by_cases k : ∃ i < n, x i = p ∨ y i = p
    · obtain ⟨i,j,v⟩ := k
      rcases (e.shape.le _ j.le).eq_or_lt with h|h
      · have U := v.elim id (h.trans ·)
        exact B.proper ih e M H Q P Z j U (h.symm.trans U)
      exact D _ _ _ _ H C' Q P Z _ _ _ e M _ j h v
    push Not at k
    by_cases Y : y n = p
    · rcases ((e.shape.le _ le_rfl).trans_eq Y).eq_or_lt with X|X
      · exact reset_equal_end hreg A w I e X Y H M Q P Z
      exact reset_terminal_input w e X Y H M Q P Z
    have V (i) (j : i ≤ n) : y i ≠ p := j.eq_or_lt.elim
      (fun h => h.symm ▸ Y) (fun h => (k _ h).2)
    by_cases X : x n = p
    · have L := reset_terminal_source hreg I (X.symm ▸ w) e
        ((e.shape.le _ le_rfl).lt_of_ne (fun t => Y (t.symm.trans X))) H M C' Q Z
      refine L.congr ?_ (fun _ j => (Function.update_of_ne (V _ j) _ _).symm)
      intro i j
      rcases j.eq_or_lt with rfl|j
      · simp [X]
      simp [j.ne,(k _ j).1]
    have U (i) (j : i ≤ n) : x i ≠ p := j.eq_or_lt.elim
      (fun h => h.symm ▸ X) (fun h => (k _ h).1)
    exact (H.keep _ _ _ e M).congr
      (fun _ j => (Function.update_of_ne (U _ j) _ _).symm)
      (fun _ j => (Function.update_of_ne (V _ j) _ _).symm)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.reset_of_edges
