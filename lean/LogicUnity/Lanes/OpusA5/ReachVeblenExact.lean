import LogicUnity.Lanes.OpusA5.ReachVeblenUpper

/-!
# LogicUnity.Lanes.OpusA5.ReachVeblenExact

The exact reach of `φ(k+1,0)` (rows `0, 1`): `φ(k+1,0) ≤₁ c ↔ φ(k+1,0) ≤ c ≤ φ(k+1,0)·(k+2)`.
For `k = 0` this is OpusA3's `reach_epsilon_zero_iff`.  The formula
`∃ w₀ … w_{k+1} (w_i + w₀ = w_{i+1} (i ≤ k) ∧ w₀ ≤₁ w_{k+1} ∧ w₀ ≠ w_{k+1})` is witnessed by
`w_i = φ(k+1,0)·(i+1)` below `φ(k+1,0)·(k+2) + 1`, but not below `φ(k+1,0)` (lane OpusA's
`veblen_zero_le_of_reach_mul`).
-/

namespace LogicUnity.Lanes.OpusA5

open OriginalProblems.Patterns Ordinal Order LogicUnity.Lanes.OpusA LogicUnity.Lanes.OpusA3

variable {allowed : ℕ → Prop} {R : Rows}

/-- `φ(k+1,0)` does not reach `φ(k+1,0)·(k+2) + 1` (rows `0, 1`). -/
theorem not_reach_veblen_mul_succ (hR : presents allowed true R) (h1 : allowed 1)
    (hal : ∀ k, allowed k → k ≤ 1) (k : ℕ) :
    ¬ R 1 (veblen ((k + 1 : ℕ) : Ord) 0)
      (veblen ((k + 1 : ℕ) : Ord) 0 * ((k + 2 : ℕ) : Ord) + 1) := by
  intro hr
  set a : Ord := veblen ((k + 1 : ℕ) : Ord) 0 with ha_def
  have ha0 : 0 < a := veblen_pos
  have htop := reach_veblen_zero_mul hR h1 hal k
  let p : Matrix := .conj (chain k) (.conj (.row 1 0 (k + 1)) (.neg (.eqn 0 (k + 1))))
  have hs : p.inScope ((k + 2) + 0) := by
    simp only [p, Matrix.inScope]
    exact ⟨chain_inScope k _ (by omega), ⟨by omega, by omega⟩, by omega, by omega⟩
  let t : Fin (k + 2) → Ord := fun i => a * ((i.val + 1 : ℕ) : Ord)
  have hle : ∀ i : Fin (k + 2), t i ≤ a * ((k + 2 : ℕ) : Ord) := fun i =>
    mul_le_mul_left' (by exact_mod_cast (show i.val + 1 ≤ k + 2 by omega)) a
  have hne : a ≠ a * ((k + 2 : ℕ) : Ord) := by
    intro h
    have : a * ((1 : ℕ) : Ord) < a * ((k + 2 : ℕ) : Ord) :=
      (mul_lt_mul_iff_right₀ ha0).2 (by exact_mod_cast (show 1 < k + 2 by omega))
    simp only [Nat.cast_one, mul_one] at this
    exact this.ne h
  obtain ⟨t', ht', hp⟩ := pull hR h1 hr (k + 2) 0 p hs (fun _ => 0) (by intro i hi; omega) t
    (fun i => (hle i).trans_lt (lt_add_one _)) (by
      simp only [p, Matrix.eval, chain_eval]
      refine ⟨fun i hi => ?_, ⟨h1, ?_⟩, ?_⟩
      · rw [env_lt (by omega), env_lt (by omega), env_lt (by omega)]
        simp only [t]
        push_cast
        rw [mul_one, ← mul_add_one]
      · rw [env_lt (by omega), env_lt (by omega)]
        show R 1 (a * ((0 + 1 : ℕ) : Ord)) (a * ((k + 2 : ℕ) : Ord))
        rw [show ((0 + 1 : ℕ) : Ord) = 1 by simp, mul_one]; exact htop
      · rw [env_lt (by omega), env_lt (by omega)]
        show ¬ (a * ((0 + 1 : ℕ) : Ord) = a * ((k + 2 : ℕ) : Ord))
        rw [show ((0 + 1 : ℕ) : Ord) = 1 by simp, mul_one]; exact hne)
  simp only [p, Matrix.eval, chain_eval] at hp
  obtain ⟨hch, ⟨-, hrow⟩, hneq⟩ := hp
  have hmul := chain_mul (env (k + 2) t' fun _ => 0) k hch (k + 1) le_rfl
  rw [hmul] at hrow hneq
  set u := env (k + 2) t' (fun _ => 0) 0 with hu_def
  have hu0 : 0 < u := by
    rcases eq_or_ne u 0 with h0 | h0
    · exact absurd (by rw [h0, zero_mul]) hneq
    · exact pos_iff_ne_zero.2 h0
  have hlow := veblen_zero_le_of_reach_mul hR h1 k hu0 hrow
  have hua : u < a := by rw [hu_def, env_lt (by omega)]; exact ht' _
  exact absurd hlow (not_le.2 hua)

/-- **Exact reach of `φ(k+1,0)`** (rows `0, 1`). -/
theorem reach_veblen_zero_iff (hR : presents allowed true R) (h1 : allowed 1)
    (hal : ∀ k, allowed k → k ≤ 1) (k : ℕ) (c : Ord) :
    R 1 (veblen ((k + 1 : ℕ) : Ord) 0) c ↔
      veblen ((k + 1 : ℕ) : Ord) 0 ≤ c ∧ c ≤ veblen ((k + 1 : ℕ) : Ord) 0 * ((k + 2 : ℕ) : Ord) := by
  constructor
  · intro h
    refine ⟨row_le hR one_pos h1 h, not_lt.1 fun hc => not_reach_veblen_mul_succ hR h1 hal k ?_⟩
    exact row1_mono hR h1 h
      ((row_le hR one_pos h1 (reach_veblen_zero_mul hR h1 hal k)).trans le_self_add)
      (Order.add_one_le_of_lt hc)
  · rintro ⟨h1', h2'⟩
    exact row1_mono hR h1 (reach_veblen_zero_mul hR h1 hal k) h1' h2'

end LogicUnity.Lanes.OpusA5

#print axioms LogicUnity.Lanes.OpusA5.not_reach_veblen_mul_succ
#print axioms LogicUnity.Lanes.OpusA5.reach_veblen_zero_iff
