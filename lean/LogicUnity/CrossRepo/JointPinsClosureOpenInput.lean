import LogicUnity.CrossRepo.JointPinsClosureOpenTerminal

/-!
# The input side of an open predecessor

At a failed successor with an open predecessor the only
possible moved input at p has output q, and the roof must
cover p immediately.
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


open JointPinsSuccInsertInduction (CanSlideUp canSlideUp_of_lowerPin_and_not_fixedParam)
open JointPinsFiniteGapRigidity
variable {i : ℕ} {r : Ω}

include hreg in
theorem TerminalLift.input (L : TerminalLift q p) (u : q ⋖ p)
    (I : InputRigid (o) q) (M : Motion (o) c d p) : d = q := by
  classical
  refine (u.le_of_lt M.1).eq_or_lt.resolve_right ?_
  intro l
  obtain ⟨A,W,K⟩ := nonmoving_test hreg M.lo l (fun ⟨_,Y⟩ => I _ _ Y)
  let f := Function.update id q p
  have Z : f q = p := Function.update_self ..
  have g := M.lo.trans l
  have P : PosCopy c (o) A f := by
    refine ⟨OrderOn.top (f:=id) (fun _ _ _ _ h => h) W u.le,
      fun z _ h => (no_bottom hreg z h).elim,?_,?_⟩
    · intro z m
      rcases (W _ m).eq_or_lt with rfl|v
      · exact Z.trans_lt M.hi
      exact (show f z = z from Function.update_of_ne v.ne _ _).trans_lt
        (v.trans (u.lt.trans M.hi))
    exact fun _ _ _ e R => L _ _ _ e (W _ (R _ le_rfl).2)
  exact K A (fun _ m => m) _ _ _ P (Function.update_of_ne g.ne _ _) ⟨c,Z.symm ▸ M⟩

include hreg in
theorem TerminalLift.input_row (L : TerminalLift q p) (u : q ⋖ p)
    (I : InputRigid (o) q) (e : E n x y) (j : i < n)
    (Y : y i = p) (h : x i < y i) :
    x i = q ∧ y i ⋖ y n ∧ ∀ k < i, y k < q := by
  have B := descend hreg e (JointPinsCoreHardWalls.reach_refl _) j
    (e.shape.right _ _ j le_rfl) h
  have X := L.input hreg u I (Y ▸ B)
  obtain ⟨w,_,_,D⟩ := finite_motion hreg e j h I (show Reach q (x i) from
    X.symm ▸ JointPinsCoreHardWalls.reach_refl _) (iterSucc_zero.mpr X.symm)
  refine ⟨X,w,?_⟩
  intro k r
  have l := e.shape.right _ _ r j.le
  refine (u.le_of_lt (l.trans_eq Y)).lt_of_ne ?_
  intro z
  have m := (D _ r).trans_eq z.symm
  exact I _ _ (z ▸ descend hreg e (JointPinsCoreHardWalls.reach_refl _) (r.trans j)
    (l.trans w.lt) m)

include hreg in
theorem successor_open_alternative (u : q ⋖ p) (l : p < a)
    (V : FixedParam a q) (K : ¬FixedParam a p) :
    (∃ n, ∃ x y : ℕ → Ω, E n x y ∧ y n = q ∧ (∃ i ≤ n, x i < y i) ∧
      ∀ r, q < r → ¬E n x (Function.update y n r)) ∨
    (OpenTerminal q ∧ TerminalLift q p ∧ ∃ c, p ⋖ c ∧ Motion (o) c q p) := by
  classical
  by_cases D : OpenTerminal q
  · have L := D.lift u
    have M : ∃ c, Motion (o) c q p := by
      by_contra! N
      exact K (successor_terminal_lift hreg u l V L N)
    obtain ⟨c,m⟩ := M
    have I : InputRigid (o) q := fun _ _ H =>
      K (successor_of_motion hreg u l V H)
    have w := (finite_motion hreg m.2 (i:=1) (by decide) m.1 I
      (JointPinsCoreHardWalls.reach_refl q) (iterSucc_zero.mpr rfl)).1
    exact .inr ⟨D,L,c,w,m⟩
  unfold OpenTerminal at D
  push Not at D
  exact .inl D

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.TerminalLift.input_row
#print axioms LogicUnity.CrossRepo.JointPinsClosure.successor_open_alternative
