import LogicUnity.CrossRepo.DotRankWidthUpperSemanticReset
import LogicUnity.CrossRepo.PointerCoverCompare

namespace LogicUnity.CrossRepo.DotRankWidthUpperResetCheck

open Relation Ordinal LogicUnity.TrackA.Raw
open scoped Ordinal
open RawCallOrder RawBLPWellFormed RawMacroLeaves RawNodeProjection RawAffineProjection
open BOPath.Projection DotRankWidthUpperSemanticReset
open PointerCover.Stack

/-- Executable comparison of the actual pure-shadow ordinals. -/
def down (P Q : Pat) : Bool := decide (PointerCover.Stack.score (shadow Q) < PointerCover.Stack.score (shadow P))

theorem down_iff {P Q : Pat} (V : Valid P) (W : Valid Q) :
    down P Q=true ↔ pointerRank Q<pointerRank P := by
  rw [down,decide_eq_true_eq]
  exact score_lt (shadow_valid W) (shadow_valid V) (shadow_pure W) (shadow_pure V)
    (pointer_value W) (pointer_value V)

/-- Walk strictly decreasing pure-shadow calls and stop exactly at the
first semantic nondecrease. The path is a finite list of actual raw
call indices; the last index performs the reset. -/
def firstReset : Pat → List ℕ → Option Pat
  | _, [] => none
  | P, i::is =>
    (rawStep P i).bind fun Q =>
      if is.isEmpty then
        if down P Q then none else some Q
      else
        if down P Q then firstReset Q is else none

theorem firstReset_sound {P Q : Pat} (V : Valid P) {is : List ℕ}
    (S : firstReset P is=some Q) : Reset Q P := by
  induction is generalizing P with
  | nil => contradiction
  | cons i is IH =>
    obtain ⟨R,E,F⟩ := Option.bind_eq_some_iff.mp S
    have U := raw_call_valid V E
    cases is with
    | nil =>
      change (if down P R then none else some R)=some Q at F
      cases B : down P R
      · simp only [B,Bool.false_eq_true,if_false,Option.some.injEq] at F
        have L : pointerRank P≤pointerRank R := by
          by_contra! D
          have H := (down_iff V U).mpr D
          simp [B] at H
        exact F ▸ ⟨P,.refl,⟨i,E⟩,L⟩
      · simp [B] at F
    | cons j js =>
      change (if down P R then firstReset R (j::js) else none)=some Q at F
      cases B : down P R
      · simp [B] at F
      · have D : Drop R P := ⟨⟨i,E⟩,(down_iff V U).mp B⟩
        exact reset_prepend D (IH U (by simpa [B] using F))

private theorem firstReset_nonempty {P Q : Pat} {is : List ℕ} (E : firstReset P is=some Q) : is≠[] := by
  rintro rfl
  contradiction

private theorem prepend_down {P R Q : Pat} {is : List ℕ} {i : ℕ}
    (V : Valid P) (D : Drop R P) (E : rawStep P i=some R) (F : firstReset R is=some Q) :
    firstReset P (i::is)=some Q := by
  have U := raw_call_valid V E
  have X := (down_iff V U).mpr D.2
  cases is with
  | nil => contradiction
  | cons j js =>
    change (rawStep P i).bind (fun Q => if down P Q then firstReset Q (j::js) else none)=some Q
    rw [E]
    change (if down P R then firstReset R (j::js) else none)=_
    rwa [if_pos X]

theorem firstReset_complete {P Q : Pat} (V : Valid P) (H : Reset Q P) :
    ∃ is, firstReset P is=some Q := by
  obtain ⟨R,T,S,L⟩ := H
  induction T with
  | refl =>
    obtain ⟨i,E⟩ := S
    have U := raw_call_valid V E
    have X : down R Q=false := by
      cases B : down R Q
      · rfl
      · exact ((not_lt_of_ge L) ((down_iff V U).mp B)).elim
    exact ⟨[i],by simp [firstReset,E,X]⟩
  | tail X D IH =>
    obtain ⟨i,E⟩ := D.1
    have U := raw_call_valid V E
    obtain ⟨is,F⟩ := IH U
    exact ⟨i::is,prepend_down V D E F⟩

theorem reset_iff_finite_check {P Q : Pat} (V : Valid P) :
    Reset Q P ↔ ∃ is, firstReset P is=some Q :=
  ⟨firstReset_complete V,fun ⟨_,E⟩=>firstReset_sound V E⟩

#print axioms down_iff
#print axioms reset_iff_finite_check

end LogicUnity.CrossRepo.DotRankWidthUpperResetCheck
