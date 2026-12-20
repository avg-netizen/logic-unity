import LogicUnity.CrossRepo.JointPinsClosureActiveReset

/-!
# Two successive motions at an open predecessor

At a failure of the successor step, openness forces the two
successive descents to q, and an active input on which the entry
substitution fails.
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


open JointPinsSuccInsertInduction (leastTrap canSlideUp_of_lowerPin_and_not_fixedParam)

include hreg in
theorem successor_second (u : q ⋖ p) (w : p ⋖ b) (l : p < a)
    (V : FixedParam a q) (L : TerminalLift q p)
    (N : ¬AnyMotion (o) q b) : FixedParam a p := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  by_contra K
  have A := canSlideUp_of_lowerPin_and_not_fixedParam
    (fun _ h => V.mono_left (u.le_of_lt h)) l ⟨q,u.lt⟩ ((lowerPin_of_covBy u).below _) K
  have I : InputRigid (o) q :=
    fun _ _ M => K (successor_of_motion hreg u l V M)
  have D : OpenSlide (o) q p a := ⟨u,l.le,A,I,L⟩
  exact K (D.fixed_param hreg (D.entry_short hreg w N))

include hreg in
theorem successor_two_alternative (u : q ⋖ p) (l : p < a)
    (V : FixedParam a q) (K : ¬FixedParam a p) :
    (∃ n, ∃ x y : ℕ → Ω, E n x y ∧ y n = q ∧ (∃ i ≤ n, x i < y i) ∧
      ∀ r, q < r → ¬E n x (Function.update y n r)) ∨
    (OpenTerminal q ∧ ∃ D : OpenSlide (o) q p a,
      ¬EntryRule (o) q p (leastTrap D.bound) ∧
      ∃ b c, p ⋖ b ∧ b ⋖ c ∧ Motion (o) b q p ∧ Motion (o) c q b) := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  rcases successor_open_alternative hreg u l V K with N|⟨O,L,b,w,M⟩
  · exact .inl N
  have A := canSlideUp_of_lowerPin_and_not_fixedParam
    (fun _ h => V.mono_left (u.le_of_lt h)) l ⟨q,u.lt⟩ ((lowerPin_of_covBy u).below _) K
  have I : InputRigid (o) q :=
    fun _ _ N => K (successor_of_motion hreg u l V N)
  have D : OpenSlide (o) q p a := ⟨u,l.le,A,I,L⟩
  have J : AnyMotion (o) q b := by
    by_contra H
    exact K (successor_second hreg u w l V L H)
  obtain ⟨_,H⟩ := J
  obtain ⟨c,z⟩ := exists_covBy_of_noMaxOrder b
  exact .inr ⟨O,D,fun R => K (D.fixed_param hreg R),b,c,w,z,M,H.trim z⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.successor_second
#print axioms LogicUnity.CrossRepo.JointPinsClosure.successor_two_alternative
