import LogicUnity.CrossRepo.JointPinsClosureTailNear

/-!
# Nonfinite roofs without finite proper inputs

Under a rooted copy all low entries retain their copied values.
Only a last moving source and the terminal source can change.
The two restorations therefore work without fixing the lower part.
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


variable {F : Finset Ω} {f : Ω → Ω} {i : ℕ} {r : Ω}

include hreg in
theorem RootMap.keep_moving (B : RootMap q a r F f) (D : LongRigid (o) q)
    (e : E n x y) (M : On F n x y) (v : ¬NearLayer q (y n))
    (Y : ∀ i < n, ¬FiniteLayer q (y i)) (j : i < n) (U : FiniteLayer q (x i)) :
    E n (tailReset q f ∘ x) (tailReset q f ∘ y) := by
  have R := D.2 _ U
  have k := (e.shape.le _ j.le).lt_of_ne fun b => Y _ j (b ▸ U)
  have r := e.shape.left _ _ j le_rfl
  have s : x i < f (y i) :=
    (B.lower (M _ j.le).1 U).trans_lt (B.copy.mono _ (M _ j.le).1 _ (M _ j.le).2 k)
  have g : x i < f (x n) :=
    (B.lower (M _ j.le).1 U).trans_lt (B.copy.mono _ (M _ j.le).1 _ (M _ le_rfl).1 r)
  obtain ⟨m,h⟩ := U
  have A := restore_moving hreg e j k D.1 R h B.copy M B.root B.fixed s.le g
  have X : Function.update (f ∘ x) i (x i) i = x i := Function.update_self ..
  have J := (finite_motion hreg A j (X.trans_lt s) D.1
    (X.symm ▸ R) (X.symm ▸ h)).1
  have T := (finite_motion hreg e j k D.1 R h).1
  have low := (finite_motion hreg e j k D.1 R h).2.2.2
  have V := image_shape e.shape B.mono M
  have W := tighten_last A j J (a:=tailReset q f (x n)) (by
    rw [X,←tail_in (f:=f) (show FiniteLayer q (x i) from ⟨m,h⟩)]
    exact V.left _ _ j le_rfl)
    ((V.le _ le_rfl).trans_eq (tail_far v))
  refine W.congr ?_ ?_
  · intro t d
    rcases d.eq_or_lt with rfl|d
    · rw [Function.update_self]; rfl
    rw [Function.update_of_ne d.ne]
    by_cases b : t = i
    · subst t
      exact X.trans (tail_in ⟨m,h⟩).symm
    rw [Function.update_of_ne b]
    have h' := low t (last_index e.shape j T d.le (e.shape.right _ _ d le_rfl) b)
    exact (B.before h'.le).symm
  intro t d
  rcases d.eq_or_lt with rfl|d
  · exact (tail_far v).symm
  exact (tail_out (Y _ d)).symm

include hreg in
theorem RootMap.keep_last (B : RootMap q a r F f) (D : LongRigid (o) q)
    (e : E n x y) (M : On F n x y) (v : ¬NearLayer q (y n))
    (Y : ∀ i < n, ¬FiniteLayer q (y i)) (X : ∀ i < n, ¬FiniteLayer q (x i)) :
    E n (tailReset q f ∘ x) (tailReset q f ∘ y) := by
  have KY (i) (u : i ≤ n) : (f ∘ y) i = (tailReset q f ∘ y) i := by
    rcases u.eq_or_lt with rfl|u
    · exact (tail_far v).symm
    exact (tail_out (Y _ u)).symm
  by_cases J : FiniteLayer q (x n)
  · have e' := B.copy.keep _ _ _ e M
    have g := NearLayer.apart (show NearLayer q (x n) from .inr J) v
    have l (i) (u : i < n) : x i < q := lt_of_not_ge fun h =>
      X _ u (J.lower h (e.shape.left _ _ u le_rfl).le)
    rcases J.le.eq_or_lt with r|r
    · refine e'.congr ?_ KY
      intro i h
      rcases h.eq_or_lt with rfl|h
      · exact (B.before r.ge).symm
      exact (tail_out (X _ h)).symm
    have V := image_shape e.shape B.mono M
    have s := (show x n = tailReset q f (x n) from (tail_in J).symm).le.trans
      ((V.le _ le_rfl).trans_eq (tail_far v))
    have R := D.2 _ J
    obtain ⟨m,I⟩ := J
    have A := restore_end hreg e r g D.1 R I l B.copy M B.root B.fixed s
      (B.closed _ (M _ le_rfl).2)
    refine A.congr ?_ KY
    intro i h
    rcases h.eq_or_lt with rfl|h
    · rw [Function.update_self]
      exact (tail_in ⟨m,I⟩).symm
    rw [Function.update_of_ne h.ne]
    exact (tail_out (X _ h)).symm
  refine (B.copy.keep _ _ _ e M).congr ?_ KY
  intro i h
  rcases h.eq_or_lt with rfl|h
  · exact (tail_out J).symm
  exact (tail_out (X _ h)).symm

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootMap.keep_moving
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RootMap.keep_last

