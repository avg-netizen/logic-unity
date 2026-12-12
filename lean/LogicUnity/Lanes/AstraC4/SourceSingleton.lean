import LogicUnity.TrackC.ProofsDim3General
import LogicUnity.Lanes.OpusC.Normalize

/-! A source singleton in the leading digit support is visible from the left
marker under strict orientation. Its two binary diagonals must agree. -/

namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.OpusC Matrix

/-- A leading state with no incoming off-diagonal digit entries. -/
def SourceSingleton (I : MatrixInterp 4) (s : Fin 4) : Prop :=
  ∀ a, IsDigit a → ∀ i, i ≠ s → leading I a i s = 0

variable (I : MatrixInterp 4) (s : Fin 4) (hsrc : SourceSingleton I s)

include hsrc

private theorem source_col (a : Sym) (ha : IsDigit a) (i : Fin 5) (hi : i ≠ s.castSucc) :
    I.mat a i s.castSucc = 0 := by
  refine Fin.lastCases ?_ (fun j => ?_) i hi
  · intro _
    exact (I.bottom_row a s.castSucc).trans (if_neg (Fin.castSucc_ne_last s))
  · intro h
    exact hsrc a ha j (fun e => h (congrArg Fin.castSucc e))

/-- Erasing the unused marker entries would isolate an unseen source. -/
theorem sourceSingleton_seen (h00 : ∀ a, 1 ≤ I.mat a 0 0) (hw : I.WeaklyOrients)
    {r : Rule} (hs : I.StrictlyOrients r) : 0 < I.mat .lmark 0 s.castSucc := by
  classical
  by_contra! hn
  have hz := le_antisymm hn (I.nonneg .lmark 0 s.castSucc)
  have hs0 : s.castSucc ≠ 0 := by
    intro h
    rw [h] at hz
    linarith [h00 .lmark]
  have hsl := Fin.castSucc_ne_last s
  apply dim4_no_isolated_col (normMarkers I) s.castSucc hs0 hsl
    (normMarkers_first I h00) (normMarkers_weak I hw) _ r (normMarkers_strict I hs)
  intro a i hi
  by_cases hd : IsDigit a
  · have hmarks : a ≠ .lmark ∧ a ≠ .rmark := by cases a <;> simp_all [IsDigit]
    rw [normMarkers_digit I a hmarks]
    exact source_col I s hsrc a hd i hi
  cases a <;> try exact False.elim (hd trivial)
  case lmark =>
    change (if Kept i then I.mat .lmark i s.castSucc else 0) = 0
    split_ifs with hk
    · rcases hk with h | h
      · exact h ▸ hz
      · rw [h, I.bottom_row, if_neg hsl]
    · rfl
  case rmark =>
    change (if Kept s.castSucc then I.mat .rmark i s.castSucc else 0) = 0
    exact if_neg (fun hk => hk.elim hs0 hsl)

private theorem mul_source_digit (M : Matrix (Fin 5) (Fin 5) ℝ) (a : Sym)
    (ha : IsDigit a) (i : Fin 5) :
    (M * I.mat a) i s.castSucc = M i s.castSucc * leading I a s s := by
  rw [Matrix.mul_apply, Finset.sum_eq_single s.castSucc]
  · rfl
  · intro j _ hj
    simp [source_col I s hsrc a ha j hj]
  · simp

private theorem source_scalar_constraints (hw : I.WeaklyOrients)
    (seen : 0 < I.mat .lmark 0 s.castSucc) :
    let G := fun a => leading I a s s
    G .t ≤ G .d0 ∧ G .f * G .f ≤ G .d1 ∧
      G .f * G .d1 = G .d0 * G .t ∧ G .f * G .d2 = G .d1 * G .f ∧
      G .t * G .d1 = G .d2 * G .f := by
  have mul (a : Sym) (ha : IsDigit a) (M : Matrix (Fin 5) (Fin 5) ℝ) (i : Fin 5) :=
    mul_source_digit I s hsrc M a ha i
  have l0 := hw .l0 0 s.castSucc
  have l1 := hw .l1 0 s.castSucc
  simp only [Rule.lhs, Rule.rhs, MatrixInterp.eval, Matrix.mul_one, ← Matrix.mul_assoc,
    mul .f trivial, mul .t trivial,
    mul .d0 trivial, mul .d1 trivial] at l0 l1
  rw [mul_assoc] at l1
  have eqn (q : Rule) (hq : DigitRule q) := digit_eq_diagonal I hw hq s.castSucc
  refine ⟨(mul_le_mul_iff_right₀ seen).mp l0, (mul_le_mul_iff_right₀ seen).mp l1, ?_, ?_, ?_⟩
  · simpa only [Rule.lhs, Rule.rhs, MatrixInterp.eval, Matrix.mul_one,
      mul .d1 trivial, mul .t trivial, leading, Matrix.submatrix_apply] using eqn .f1 trivial
  · simpa only [Rule.lhs, Rule.rhs, MatrixInterp.eval, Matrix.mul_one,
      mul .d2 trivial, mul .f trivial, leading, Matrix.submatrix_apply]
      using eqn .f2 trivial
  · simpa only [Rule.lhs, Rule.rhs, MatrixInterp.eval, Matrix.mul_one,
      mul .d1 trivial, mul .f trivial, leading, Matrix.submatrix_apply]
      using eqn .t1 trivial

private theorem source_positive_scalars (hw : I.WeaklyOrients)
    (seen : 0 < I.mat .lmark 0 s.castSucc) (hf : 0 < leading I .f s s) :
    leading I .t s s = leading I .f s s ∧
      leading I .d0 s s = leading I .d1 s s ∧ leading I .d2 s s = leading I .d1 s s ∧
      0 < leading I .d1 s s := by
  obtain ⟨_, hfb, h1, h2, h3⟩ := source_scalar_constraints I s hsrc hw seen
  have hb := (mul_pos hf hf).trans_le hfb
  rw [mul_comm (leading I .d1 s s)] at h2
  have hcb := mul_left_cancel₀ hf.ne' h2
  rw [hcb, mul_comm (leading I .d1 s s)] at h3
  have htf := mul_right_cancel₀ hb.ne' h3
  rw [htf, mul_comm (leading I .d0 s s)] at h1
  exact ⟨htf, (mul_left_cancel₀ hf.ne' h1).symm, hcb, hb⟩

/-- The binary difference vanishes on every strict interpretation's source singleton. -/
theorem sourceSingleton_binary_eq (h00 : ∀ a, 1 ≤ I.mat a 0 0) (hw : I.WeaklyOrients)
    {r : Rule} (hs : I.StrictlyOrients r) : leading I .t s s = leading I .f s s := by
  have seen := sourceSingleton_seen I s hsrc h00 hw hs
  rcases (I.nonneg .f s.castSucc s.castSucc).eq_or_lt with hf | hf
  · obtain ⟨hta, _, h1, _, _⟩ := source_scalar_constraints I s hsrc hw seen
    change 0 = leading I .f s s at hf
    dsimp only at h1 hta
    rw [← hf, zero_mul] at h1
    rw [← hf]
    rcases mul_eq_zero.mp h1.symm with ha | ht
    · exact le_antisymm (hta.trans_eq ha) (I.nonneg _ _ _)
    · exact ht
  · exact (source_positive_scalars I s hsrc hw seen hf).1

/-- A positive binary diagonal forces all ternary diagonals to agree and be positive. -/
theorem sourceSingleton_ternary_of_pos (h00 : ∀ a, 1 ≤ I.mat a 0 0)
    (hw : I.WeaklyOrients) {r : Rule} (hs : I.StrictlyOrients r) (hf : 0 < leading I .f s s) :
    leading I .d0 s s = leading I .d1 s s ∧ leading I .d2 s s = leading I .d1 s s ∧
      0 < leading I .d1 s s :=
  (source_positive_scalars I s hsrc hw (sourceSingleton_seen I s hsrc h00 hw hs) hf).2

end LogicUnity.Lanes.AstraC4
