import LogicUnity.Lanes.OpusA5.ReachPrincipalTop

/-!
# LogicUnity.Lanes.OpusA5.ReachPrincipalExact

The exact reach of `φ(ω,0)` (rows `0, 1`): `φ(ω,0) ≤₁ c ↔ φ(ω,0) ≤ c ≤ φ(ω,0)·ω`.

The formula `∃ u v (u < v ∧ u ≤₁ v ∧ u + v = v)` holds below `φ(ω,0)·ω + 1` (witness
`u = φ(ω,0)`, `v = φ(ω,0)·ω`, by `reach_veblen_omega_top`) but not below `φ(ω,0)`: `u + v = v`
gives `u·k < v` for all `k`, so `u ≤₁ v` forces `φ(ω,0) ≤ u` (lane OpusA's argument).
-/

namespace LogicUnity.Lanes.OpusA5

open OriginalProblems.Patterns Ordinal Order LogicUnity.Lanes.OpusA LogicUnity.Lanes.OpusA3

variable {allowed : ℕ → Prop} {R : Rows}

/-- Lower bound, absorbing form: `0 < u < v`, `u + v = v`, `u ≤₁ v` give `φ(ω,0) ≤ u`. -/
theorem veblen_omega_le_of_reach_absorb (hR : presents allowed true R) (h1 : allowed 1)
    {u v : Ord} (hu : 0 < u) (huv : u < v) (hadd : u + v = v) (h : R 1 u v) :
    veblen ω 0 ≤ u := by
  have habs : ∀ k : ℕ, u * (k : Ord) + v = v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, mul_add_one, add_assoc, hadd, ih]
  have hmul : ∀ k : ℕ, u * (k : Ord) < v := by
    intro k
    calc u * (k : Ord) < u * ((k + 1 : ℕ) : Ord) :=
          (mul_lt_mul_iff_right₀ hu).2 (by exact_mod_cast Nat.lt_succ_self k)
      _ ≤ u * ((k + 1 : ℕ) : Ord) + v := le_self_add
      _ = v := habs _
  have key : ∀ n : ℕ, veblen ((n + 1 : ℕ) : Ord) 0 ≤ u := fun n =>
    veblen_zero_le_of_reach_mul hR h1 n hu
      (row1_mono hR h1 h (le_mul_left u (by exact_mod_cast (by omega : 0 < n + 2))) (hmul _).le)
  exact (isNormal_veblen_zero.le_iff_forall_le isSuccLimit_omega0 (b := u)).2 (by
    intro o ho
    obtain ⟨n, rfl⟩ := lt_omega0.1 ho
    exact (veblen_zero_lt_veblen_zero.2 (by exact_mod_cast Nat.lt_succ_self n)).le.trans (key n))

/-- `φ(ω,0)` does not reach `φ(ω,0)·ω + 1` (rows `0, 1`). -/
theorem not_reach_top_succ (hR : presents allowed true R) (h1 : allowed 1)
    (hal : ∀ k, allowed k → k ≤ 1) :
    ¬ R 1 (veblen ω 0) (veblen ω 0 * ω + 1) := by
  intro hr
  set a : Ord := veblen ω 0
  let p : Matrix := .conj (.neg (.le 1 0)) (.conj (.row 1 0 1) (.add 0 1 1))
  have hs : p.inScope (2 + 0) := by simp [p, Matrix.inScope]
  have htop := reach_veblen_omega_top hR h1 hal
  have hlt : a < a * ω := principal_top.1
  have hfix : a + a * ω = a * ω := principal_top.2.add_eq_right hlt
  obtain ⟨t', ht', hp⟩ := pull hR h1 hr 2 0 p hs (fun _ => 0) (by intro i hi; omega)
    (fun i : Fin 2 => if i.val = 0 then a else a * ω) (by
      rintro ⟨i, hi⟩
      rcases i with _ | _ | i
      · exact hlt.trans (lt_add_one _)
      · exact lt_add_one _
      · omega)
    (by
      simp only [p, Matrix.eval, env]
      simpa [not_le.2 hlt, h1, hfix] using htop)
  simp only [p, Matrix.eval, env] at hp
  simp only [show (0 : ℕ) < 2 by omega, show (1 : ℕ) < 2 by omega, dite_true] at hp
  obtain ⟨hle, ⟨-, hrow⟩, -, hsum⟩ := hp
  set u := t' ⟨0, by omega⟩
  set v := t' ⟨1, by omega⟩
  have huv : u < v := not_le.1 hle
  have hu : 0 < u := by
    rcases eq_or_ne u 0 with h0 | h0
    · rw [h0] at hrow huv; exact absurd hrow (not_reach_zero hR h1 huv)
    · exact pos_iff_ne_zero.2 h0
  exact absurd (ht' ⟨0, by omega⟩) (not_lt.2 (veblen_omega_le_of_reach_absorb hR h1 hu huv hsum hrow))

/-- **Exact reach of `φ(ω,0)`** (rows `0, 1`). -/
theorem reach_veblen_omega_iff (hR : presents allowed true R) (h1 : allowed 1)
    (hal : ∀ k, allowed k → k ≤ 1) (c : Ord) :
    R 1 (veblen ω 0) c ↔ veblen ω 0 ≤ c ∧ c ≤ veblen ω 0 * ω := by
  constructor
  · intro h
    refine ⟨row_le hR one_pos h1 h, not_lt.1 fun hc => not_reach_top_succ hR h1 hal ?_⟩
    exact row1_mono hR h1 h (principal_top.1.le.trans le_self_add) (Order.add_one_le_of_lt hc)
  · rintro ⟨h1', h2'⟩
    exact row1_mono hR h1 (reach_veblen_omega_top hR h1 hal) h1' h2'

end LogicUnity.Lanes.OpusA5

#print axioms LogicUnity.Lanes.OpusA5.veblen_omega_le_of_reach_absorb
#print axioms LogicUnity.Lanes.OpusA5.not_reach_top_succ
#print axioms LogicUnity.Lanes.OpusA5.reach_veblen_omega_iff
