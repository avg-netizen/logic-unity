import LogicUnity.CrossRepo.JointPinsClosureActiveCopy

/-!
# Restoring a moving row with active input

First lower the output to q, carry the row through the given copy,
and pull the input back through its entry substitution. The final
output can then be raised by terminal lift.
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


variable {r u' v : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}

omit [LinearOrder Ω] [WellFoundedLT Ω] in
theorem support_lower (M : On F n x y) (Q : q ∈ F) :
    On F n (Function.update x i q) y := by
  intro k h
  by_cases t : k = i
  · subst k
    rw [Function.update_self]
    exact ⟨Q,(M _ h).2⟩
  rw [Function.update_of_ne t]
  exact M _ h

theorem OpenSlide.restore_pin (D : OpenSlide (o) q p a)
    (e : E n x y) (j : i < n) (k : x i < y i)
    (U : ActivePin (o) q (x i))
    (J : E n (activeReset (o) q f ∘ Function.update x i q) (activeReset (o) q f ∘ y))
    (w : activeReset (o) q f (y i) ⋖ activeReset (o) q f (y n))
    (h : Shape n (activeReset (o) q f ∘ x) (activeReset (o) q f ∘ y)) :
    E n (activeReset (o) q f ∘ x) (activeReset (o) q f ∘ y) := by
  rcases U.1.le.eq_or_lt with z|l
  · rwa [show Function.update x i q = x from z.symm ▸ Function.update_eq_self ..] at J
  obtain ⟨v,_,C',_⟩ := (D.floor hreg).moving hreg U.1 e j k
  have i0 := (U.1.replace l e j v C').1
  let g := activeReset (o) q f
  have A : (g ∘ Function.update x i q) i = q := by
    rw [Function.comp_apply,Function.update_self]
    exact active_in (ActivePin.root _ _)
  have X : g (x i) = x i := active_in U
  have B := (D.terminal hreg U.1).raise_to l J j i0 w A
    (by rw [Function.comp_apply,Function.update_of_ne j.ne']
        exact X.symm.trans_lt (h.left _ _ j le_rfl))
    (X.ge.trans (h.le _ j.le))
  refine B.congr ?_ (fun _ _ => rfl)
  intro t l
  by_cases m : t = i
  · subst t
    exact (Function.update_self ..).trans X.symm
  simp [m]

theorem ActiveCopy.moving (B : ActiveCopy (o) q p d c r F f)
    (D : OpenSlide (o) q p a) (R : EntryRule (o) q p d)
    (e : E n x y) (M : On F n x y) (T : MovingTail hreg q n x y i)
    (U : ActivePin (o) q (y i)) :
    E n (activeReset (o) q f ∘ x) (activeReset (o) q f ∘ y) := by
  obtain ⟨X,_,Y⟩ := U.moving hreg T e
  have j := T.index
  have E' := (D.floor hreg).lower hreg T.source e j T.moves
  have V := support_lower (i:=i) M B.root
  have K := B.copy.keep _ _ _ E' V
  have O := active_order (o) B.toRootMap
  let g := activeReset (o) q f
  have W : g (y i) ⋖ g (y n) := by simpa only [g,active_in U,active_in Y] using T.step
  refine D.restore_pin hreg e j T.moves X ?_ W (image_shape e.shape O M)
  have A : (f ∘ Function.update x i q) i = q := by simp [B.fixed]
  have C' : (g ∘ Function.update x i q) i = q := by
    rw [Function.comp_apply,Function.update_self]
    exact active_in (ActivePin.root _ _)
  have L := R _ _ _ _ B _ (M _ j.le).2 U ⟨_,T.bottom⟩ _ (M _ le_rfl).2 T.step
  have G : EntryLift q ((g ∘ y) i) ((f ∘ y) i) := by
    rw [Function.comp_apply,show g (y i) = y i from active_in U]
    exact L
  refine G.pull K j A (image_shape E'.shape O V) W C' ?_
  intro t h
  obtain ⟨Z,l⟩ := T.low t h
  have u := Z.symm.trans_lt l
  refine ⟨(B.copy.mono _ (M _ (h.trans j).le).2 _ B.root u).trans_eq B.fixed,
    ?_,active_before _ u⟩
  simp only [Function.comp_apply,Function.update_of_ne h.ne]
  exact active_before _ l

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ActiveCopy.moving
