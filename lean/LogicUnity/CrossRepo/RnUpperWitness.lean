import LogicUnity.CrossRepo.RnUpperWitnessSigma
import LogicUnity.CrossRepo.RnSerialCalibrationEpoch

/-!
# Upper witnesses (U_n) reduced to row-one reach; the first pair re-derived

Lane: claudep, upper witness (U₁).  Draft: `notes/drafts/I1-RN-UPPER-WITNESS-draft.md`.
Setting: `presents (· ≤ 2) false rows` alone.

* `roots_epsilon_zero`, **`firstPair_via_roots`**: the general Σ₂ law
  `RnUpperWitness.pair_of_roots` (no hypothesis on row two) applied to `E = ε₀`, `m = 1`,
  gives `ε₀·ω <₂ ε₀·ω + ε₀` again — a second proof of A-R1032 that never uses the diagonality
  of row two below `ε₀·(ω+1)` (only row-one reach, from the pure-R₁ block laws).
* **`upper_of_roots`**: for `n ≥ 1` and `E = ε_(ω^n)`, the reach of the block roots of `E`
  (`Roots rows E`) and the single reach fact `E·ω ≤₁ E·(ω+1) + n` give the whole upper
  witness (U_n) of `RnSigmaOmegaOmega.sigma_eq_of_upper`.  The row-two half is
  `pair_of_roots` with `m = n + 1`; `E ≤₁ E·(ω+1)+n` is `E ≤₁ E·ω` (closure of the block
  roots) composed with the hypothesis.
* **`sigma_eq_of_roots`**: hence σ = ε_(ω^ω) from row-one reach facts alone.
-/

namespace LogicUnity.CrossRepo.RnUpperWitness

open Classical Ordinal OriginalProblems.Patterns
open LogicUnity.CrossRepo.RnSerialCalibration
open scoped Ordinal

variable {rows : Rows}

/-! ### 1. `E = ε₀`: the first pair again -/

/-- The block roots of `ε₀` reach across their blocks (row one = pure R₁ there). -/
theorem roots_epsilon_zero (hR : presents (· ≤ 2) false rows) : Roots rows ε₀ where
  pos := epsilon_pos 0
  lim := fun _ ho => RnSigmaOmegaOmega.add_one_lt_epsilon ho
  blk := by
    intro k hk c hc
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hlt : ε₀ * ((j + 1 : ℕ) : Ord) + c < ε₀ * ω := by
      have h1 : ε₀ * ((j + 1 : ℕ) : Ord) + c < ε₀ * ((j + 1 + 1 : ℕ) : Ord) := by
        rw [mul_nat_succ (j + 1)]; exact (add_lt_add_iff_left _).2 hc
      exact h1.trans (mul_nat_lt_omega (epsilon_pos 0) _)
    rw [agree_P hR (hlt.le.trans le_self_add)]
    have h := RnFirstPairWitness.reach_mul j (ε₀ * ((j : Ord) + 1) + c) le_self_add
    simpa [Nat.cast_succ] using h
  top := by
    intro c hc
    rw [agree_P hR (add_le_add le_rfl hc.le)]
    exact RnFirstPairWitness.reach_omega le_self_add

theorem epsilon_zero_mul_omega_lt : ε₀ * ω < ε_ (ω ^ ((1 : ℕ) : Ord)) := by
  have hg := RnSigmaOmegaOmega.gap 0
  have h01 : ε₀ ≤ ε_ (ω ^ ((0 : ℕ) : Ord)) := (veblen_right_strictMono 1).monotone (zero_le (a := (ω ^ ((0 : ℕ) : Ord))))
  have hle : ε₀ * ω ≤ ε_ (ω ^ ((0 : ℕ) : Ord)) * (ω + 1) + ((0 : ℕ) : Ord) := by
    simp only [Nat.cast_zero, add_zero]
    exact (mul_le_mul' h01 le_self_add)
  exact hle.trans_lt (by simpa using hg)

/-- **The first pair through the general law** (second proof of A-R1032). -/
theorem firstPair_via_roots (hR : presents (· ≤ 2) false rows) :
    rows 2 (ε₀ * ω) (ε₀ * ω + ε₀) :=
  pair_of_roots hR (roots_epsilon_zero hR) le_rfl epsilon_zero_mul_omega_lt

/-! ### 2. `E = ε_(ω^n)`: the upper witnesses -/

theorem eps_pow_mul_omega_lt (n : ℕ) :
    ε_ (ω ^ (n : Ord)) * ω < ε_ (ω ^ ((n + 1 : ℕ) : Ord)) :=
  (le_self_add.trans (le_of_eq (mul_add_one _ _).symm) |>.trans le_self_add).trans_lt
    (RnSigmaOmegaOmega.gap n)

/-- **(U_n) from row-one reach.** -/
theorem upper_of_roots (hR : presents (· ≤ 2) false rows) {n : ℕ} (hn : 1 ≤ n)
    (hE : Roots rows (ε_ (ω ^ (n : Ord))))
    (hlh : rows 1 (ε_ (ω ^ (n : Ord)) * ω) (ε_ (ω ^ (n : Ord)) * (ω + 1) + (n : Ord))) :
    rows 1 (ε_ (ω ^ (n : Ord))) (ε_ (ω ^ (n : Ord)) * (ω + 1) + (n : Ord)) ∧
      rows 2 (ε_ (ω ^ (n : Ord)) * ω) (ε_ (ω ^ (n : Ord)) * (ω + 1)) ∧
      rows 1 (ε_ (ω ^ (n : Ord)) * ω) (ε_ (ω ^ (n : Ord)) * (ω + 1) + (n : Ord)) := by
  refine ⟨?_, ?_, hlh⟩
  · have h := hE.reach_omega hR (k := 1) le_rfl
    simp only [Nat.cast_one, mul_one] at h
    exact rows1_trans' hR h hlh
  · rw [mul_add_one]
    exact pair_of_roots hR hE (m := n + 1) (by omega) (eps_pow_mul_omega_lt n)

/-- **σ = ε_(ω^ω) from row-one reach facts alone.** -/
theorem sigma_eq_of_roots (hR : presents (· ≤ 2) false rows)
    (h : ∀ n : ℕ, 1 ≤ n → Roots rows (ε_ (ω ^ (n : Ord))) ∧
      rows 1 (ε_ (ω ^ (n : Ord)) * ω) (ε_ (ω ^ (n : Ord)) * (ω + 1) + (n : Ord))) :
    RnLimitIterationCode.iterationSup = ε_ (ω ^ ω) :=
  RnSigmaOmegaOmega.sigma_eq_of_upper hR fun n hn => upper_of_roots hR hn (h n hn).1 (h n hn).2

/-! ### 3. Only two row-one facts remain -/

/-- `Roots` from the root steps `E·k ≤₁ E·(k+1)` and the reach of `E·ω` across its block. -/
theorem roots_of_steps (hR : presents (· ≤ 2) false rows) {E : Ord} (hE0 : 0 < E)
    (hlim : ∀ o < E, o + 1 < E)
    (hstep : ∀ k : ℕ, 1 ≤ k → rows 1 (E * (k : Ord)) (E * ((k + 1 : ℕ) : Ord)))
    (htop : ∀ c < E, rows 1 (E * ω) (E * ω + c)) : Roots rows E where
  pos := hE0
  lim := hlim
  blk := fun k hk c hc => rows1_between' hR le_self_add
    (by rw [mul_nat_succ]; exact (add_lt_add_iff_left _).2 hc |>.le) (hstep k hk)
  top := htop

/-- **(U_n) from two row-one facts**: the root steps `ε_(ω^n)·k ≤₁ ε_(ω^n)·(k+1)` (`k ≥ 1`)
and `ε_(ω^n)·ω ≤₁ ε_(ω^n)·(ω+1) + n`.  Everything else — the row-two pair and the reach of
`ε_(ω^n)` — follows. -/
theorem upper_of_steps (hR : presents (· ≤ 2) false rows) {n : ℕ} (hn : 1 ≤ n)
    (hstep : ∀ k : ℕ, 1 ≤ k →
      rows 1 (ε_ (ω ^ (n : Ord)) * (k : Ord)) (ε_ (ω ^ (n : Ord)) * ((k + 1 : ℕ) : Ord)))
    (hlh : rows 1 (ε_ (ω ^ (n : Ord)) * ω) (ε_ (ω ^ (n : Ord)) * (ω + 1) + (n : Ord))) :
    rows 1 (ε_ (ω ^ (n : Ord))) (ε_ (ω ^ (n : Ord)) * (ω + 1) + (n : Ord)) ∧
      rows 2 (ε_ (ω ^ (n : Ord)) * ω) (ε_ (ω ^ (n : Ord)) * (ω + 1)) ∧
      rows 1 (ε_ (ω ^ (n : Ord)) * ω) (ε_ (ω ^ (n : Ord)) * (ω + 1) + (n : Ord)) := by
  refine upper_of_roots hR hn (roots_of_steps hR (epsilon_pos _)
    (fun _ ho => RnSigmaOmegaOmega.add_one_lt_epsilon ho) hstep ?_) hlh
  intro c hc
  refine rows1_between' hR le_self_add ?_ hlh
  rw [mul_add_one]
  exact ((add_lt_add_iff_left _).2 hc).le.trans le_self_add

/-- **σ = ε_(ω^ω) from the two row-one facts at every `ε_(ω^n)`.** -/
theorem sigma_eq_of_steps (hR : presents (· ≤ 2) false rows)
    (h : ∀ n : ℕ, 1 ≤ n →
      (∀ k : ℕ, 1 ≤ k →
        rows 1 (ε_ (ω ^ (n : Ord)) * (k : Ord)) (ε_ (ω ^ (n : Ord)) * ((k + 1 : ℕ) : Ord))) ∧
      rows 1 (ε_ (ω ^ (n : Ord)) * ω) (ε_ (ω ^ (n : Ord)) * (ω + 1) + (n : Ord))) :
    RnLimitIterationCode.iterationSup = ε_ (ω ^ ω) :=
  RnSigmaOmegaOmega.sigma_eq_of_upper hR fun n hn => upper_of_steps hR hn (h n hn).1 (h n hn).2

end LogicUnity.CrossRepo.RnUpperWitness

#print axioms LogicUnity.CrossRepo.RnUpperWitness.roots_epsilon_zero
#print axioms LogicUnity.CrossRepo.RnUpperWitness.firstPair_via_roots
#print axioms LogicUnity.CrossRepo.RnUpperWitness.upper_of_roots
#print axioms LogicUnity.CrossRepo.RnUpperWitness.sigma_eq_of_roots
#print axioms LogicUnity.CrossRepo.RnUpperWitness.roots_of_steps
#print axioms LogicUnity.CrossRepo.RnUpperWitness.upper_of_steps
#print axioms LogicUnity.CrossRepo.RnUpperWitness.sigma_eq_of_steps
