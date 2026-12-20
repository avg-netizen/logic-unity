import LogicUnity.CrossRepo.JointPinsClosureOpenPair

/-!
# Only the incoming edge requires a simultaneous restoration

An outgoing proper pin at the successor can always be reset alone
under terminal lift, even when that successor is itself movable.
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
open JointPinsFiniteGapRigidity
variable {i : ℕ} {r : Ω} {F : Finset Ω} {f : Ω → Ω}

include hreg in
theorem TerminalLift.reset_output (L : TerminalLift q p) (u : q ⋖ p)
    (A : CanSlideUp a p) (I : InputRigid (o) q)
    (e : E n x y) (j : i < n) (X : x i = p) (h : x i < y i)
    (H : PosCopy b r F f) (m : On F n x y) (Q : q ∈ F) (P : p ∈ F) (Z : f q = q) :
    E n (Function.update f p p ∘ x) (Function.update f p p ∘ y) := by
  classical
  obtain ⟨_,s,E',W⟩ := L.output_row hreg u A I e j X h
  have g := X.symm.trans_lt h
  have K := H.keep _ _ _ E' (fun k l => by
    by_cases d : k = i
    · subst k
      rw [Function.update_self]
      exact ⟨Q,(m _ l).2⟩
    rw [Function.update_of_ne d]
    exact m _ l)
  have B : (f ∘ Function.update x i q) i = q := by simp [Z]
  have R := le_of_not_gt (u.2 (Z.ge.trans_lt (H.mono _ Q _ P u.lt)))
  have Y := R.trans_lt (H.mono _ P _ (m _ j.le).2 g)
  have X' : p < (f ∘ Function.update x i q) n := by
    rw [Function.comp_apply,Function.update_of_ne j.ne']
    exact R.trans_lt (H.mono _ P _ (m _ le_rfl).1
      (X.symm.trans_lt (e.shape.left _ _ j le_rfl)))
  have N := finite_motion hreg K j (B.trans_lt (u.lt.trans Y)) I
    (show Reach q ((f ∘ Function.update x i q) i) from
      B.symm ▸ JointPinsCoreHardWalls.reach_refl _) (iterSucc_zero.mpr B.symm)
  refine (L.raise u K j s N.1 B X' Y.le).congr ?_ ?_
  · intro k l
    rw [←update_at_unique e.shape.left j.le X l]
    by_cases z : k = i
    · simp [z]
    simp [z]
  intro k l
  exact (Function.update_of_ne (W _ l) _ _).symm

include hreg in
theorem TerminalLift.high (L : TerminalLift q p) (u : q ⋖ p)
    (A : CanSlideUp a p) (I : InputRigid (o) q)
    (e : E n x y) (j : i < n) (X : x i = p ∨ y i = p)
    (D : ∃ v, y i < v ∧ v < y n) :
    x i = p ∧ y i = p ∧ ∀ B : Finset Ω, (∀ z ∈ B, z < y n) →
      ∃ g, Response n x y E E B g ∧ g q = q := by
  obtain ⟨v,w,r⟩ := D
  have h := (e.shape.le _ j.le).eq_or_lt.resolve_right fun m =>
    X.elim (fun h => (L.output_row hreg u A I e j h m).1.2 w r)
      (fun h => (L.input_row hreg u I e j h m).2.1.2 w r)
  have J := X.elim id (h.trans ·)
  exact ⟨J,h.symm.trans J,(L.pair hreg u A I).fix n x y e i j J (h.symm.trans J)⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.TerminalLift.reset_output
#print axioms LogicUnity.CrossRepo.JointPinsClosure.TerminalLift.high
