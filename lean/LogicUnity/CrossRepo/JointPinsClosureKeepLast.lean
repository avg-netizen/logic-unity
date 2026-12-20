import LogicUnity.CrossRepo.JointPinsClosureKeepFinite

/-!
# Restoring the remaining rows

If no proper input lies in the finite interval, a proper source in
that interval must move. It can be restored first, then the terminal
source can be tightened independently. Otherwise only the terminal
source may change.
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


variable {F : Finset Ω} {f : Ω → Ω} {i : ℕ}

theorem Based.outside (B : Based q a F f) (m : b ∈ F) (v : ¬FiniteLayer q b) :
    backTo q f b = f b := B.eq m (fun _ k => (v k).elim)

include hreg in
theorem Based.keep_moving (B : Based q a F f) (D : LongRigid (o) q)
    (e : E n x y) (M : On F n x y) (v : ¬NearLayer q (y n))
    (Y : ∀ i < n, ¬FiniteLayer q (y i)) (j : i < n) (U : FiniteLayer q (x i)) :
    E n (backTo q f ∘ x) (backTo q f ∘ y) := by
  have R := D.2 _ U
  have k := (e.shape.le _ j.le).lt_of_ne fun b => Y _ j (b ▸ U)
  have r := e.shape.left _ _ j le_rfl
  have s : x i < f (y i) :=
    (B.le (M _ j.le).1 (.inr U)).trans_lt (B.copy.mono _ (M _ j.le).1 _ (M _ j.le).2 k)
  have g : x i < f (x n) :=
    (B.le (M _ j.le).1 (.inr U)).trans_lt (B.copy.mono _ (M _ j.le).1 _ (M _ le_rfl).1 r)
  obtain ⟨m,h⟩ := U
  have A := restore_moving hreg e j k D.1 R h B.copy M B.root B.fixed s.le g
  have X : Function.update (f ∘ x) i (x i) i = x i := Function.update_self ..
  have J := (finite_motion hreg A j (X.trans_lt s) D.1
    (X.symm ▸ R) (X.symm ▸ h)).1
  have T := (finite_motion hreg e j k D.1 R h).1
  have low := (finite_motion hreg e j k D.1 R h).2.2.2
  have V := image_shape e.shape B.mono M
  have W := tighten_last A j J (a:=backTo q f (x n)) (by
    rw [X,←back_low (f:=f) (show NearLayer q (x i) from .inr ⟨m,h⟩)]
    exact V.left _ _ j le_rfl)
    ((V.le _ le_rfl).trans_eq (back_high v))
  refine W.congr ?_ ?_
  · intro t d
    rcases d.eq_or_lt with rfl|d
    · rw [Function.update_self]; rfl
    rw [Function.update_of_ne d.ne]
    by_cases b : t = i
    · subst t
      exact X.trans (back_low (.inr ⟨m,h⟩)).symm
    rw [Function.update_of_ne b]
    have h' := low t (last_index e.shape j T d.le (e.shape.right _ _ d le_rfl) b)
    exact (B.before (M _ d.le).1 h'.le).symm
  intro t d
  rcases d.eq_or_lt with rfl|d
  · exact (back_high v).symm
  exact (B.outside (M _ d.le).2 (Y _ d)).symm

include hreg in
theorem Based.keep_last (B : Based q a F f) (D : LongRigid (o) q)
    (e : E n x y) (M : On F n x y) (v : ¬NearLayer q (y n))
    (Y : ∀ i < n, ¬FiniteLayer q (y i)) (X : ∀ i < n, ¬FiniteLayer q (x i)) :
    E n (backTo q f ∘ x) (backTo q f ∘ y) := by
  have KY (i) (u : i ≤ n) : (f ∘ y) i = (backTo q f ∘ y) i := by
    rcases u.eq_or_lt with rfl|u
    · exact (back_high v).symm
    exact (B.outside (M _ u.le).2 (Y _ u)).symm
  by_cases J : FiniteLayer q (x n)
  · have e' := B.copy.keep _ _ _ e M
    have g := NearLayer.apart (show NearLayer q (x n) from .inr J) v
    have l (i) (u : i < n) : x i < q := lt_of_not_ge fun h =>
      X _ u (J.lower h (e.shape.left _ _ u le_rfl).le)
    rcases J.le.eq_or_lt with r|r
    · refine e'.congr ?_ KY
      intro i h
      rcases h.eq_or_lt with rfl|h
      · exact (B.before (M _ le_rfl).1 r.ge).symm
      exact (B.outside (M _ h.le).1 (X _ h)).symm
    have V := image_shape e.shape B.mono M
    have s := (show x n = backTo q f (x n) from (back_low (.inr J)).symm).le.trans
      ((V.le _ le_rfl).trans_eq (back_high v))
    have R := D.2 _ J
    obtain ⟨m,I⟩ := J
    have A := restore_end hreg e r g D.1 R I l B.copy M B.root B.fixed s
      (B.closed _ (M _ le_rfl).2)
    refine A.congr ?_ KY
    intro i h
    rcases h.eq_or_lt with rfl|h
    · rw [Function.update_self]
      exact (back_low (.inr ⟨m,I⟩)).symm
    rw [Function.update_of_ne h.ne]
    exact (B.outside (M _ h.le).1 (X _ h)).symm
  refine (B.copy.keep _ _ _ e M).congr ?_ KY
  intro i h
  rcases h.eq_or_lt with rfl|h
  · exact (B.outside (M _ le_rfl).1 J).symm
  exact (B.outside (M _ h.le).1 (X _ h)).symm

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.Based.keep_moving
#print axioms LogicUnity.CrossRepo.JointPinsClosure.Based.keep_last
