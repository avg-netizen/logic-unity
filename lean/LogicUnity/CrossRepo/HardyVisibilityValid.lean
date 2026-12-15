import LogicUnity.CrossRepo.HardyVisibility

/-! # Hardy visibility: the whole-pattern tapes are valid, and the Laver-F corollary

* `valid_pat3` — for every `Top x`, `pat3 x` is a valid BLP (`RawBLPWellFormed.Valid`).
* `hardy_pow_le_F` — with `pow_output_le_F`: for every `H : Leveled`,
  `2^(H_(t3 x)(m)) ≤ sig H (uL (m + (pat3 x).length))`.
* `hardy_pow_le_F_of_rank` — under total Laver F, every ordinal `α` of the region is the
  rank of a valid tape `P` with `2^(H_α(m)) ≤ F(m + |P|)` for all `m > 0`.
-/

namespace LogicUnity.CrossRepo.HardyVisibility

open Ordinal Order
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.TrackA.U3
open QiEvaluator RawBLPWellFormed RawOrderedCopy

/-- Every row of `L` is a valid row at its index, the first at `i`. -/
def AllRows (i : ℕ) (L : Pat) : Prop := ∀ p (h : p < L.length), RowAt (i + p) L[p]

theorem allRows_nil (i : ℕ) : AllRows i [] := fun p h => absurd h (by simp)

theorem allRows_append {i : ℕ} {L₁ L₂ : Pat} (h₁ : AllRows i L₁)
    (h₂ : AllRows (i + L₁.length) L₂) : AllRows i (L₁ ++ L₂) := by
  intro p hp
  by_cases hp1 : p < L₁.length
  · rw [List.getElem_append_left hp1]; exact h₁ p hp1
  · rw [List.getElem_append_right (by omega)]
    have hp2 : p - L₁.length < L₂.length := by simp at hp; omega
    have := h₂ (p - L₁.length) hp2
    rwa [show i + L₁.length + (p - L₁.length) = i + p by omega] at this

theorem allRows_cons {i : ℕ} {r : Row × ℕ} {L : Pat} (hr : RowAt i r) (hL : AllRows (i + 1) L) :
    AllRows i (r :: L) := by
  intro p hp
  cases p with
  | zero => simpa using hr
  | succ p =>
    have := hL p (by simpa using hp)
    simpa [show i + (p + 1) = i + 1 + p by omega] using this

theorem rowAt_root {j : ℕ} (hj : 2 < j) : RowAt j (nodeRow 0 j) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (simp [nodeRow, Increasing, fromEnd, StepAllowed]; try omega)

theorem rowAt_node {a j : ℕ} (ha : 2 < a) (haj : a < j) : RowAt j (nodeRow a j) := by
  have ha0 : a ≠ 0 := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (simp [nodeRow, ha0, Increasing, fromEnd, StepAllowed]; try omega)

theorem rowAt_unit {u a j : ℕ} (hua : u < a) (haj : a < j) : RowAt j ([u, a, j, j + 1], 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (simp [Increasing, fromEnd, StepAllowed]; try omega)

theorem rowAt_tr {u v a j : ℕ} (huv : u < v) (hva : v < a) (haj : a < j) :
    RowAt j ([u, v, a, j, j + 1], 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (simp [Increasing, fromEnd, StepAllowed]; try omega)

/-- The rows of a term are valid at their indices, read as items (with the root context
reserved for whole-pattern terms) and read as a limit forest. -/
theorem rows_enc3 : ∀ x : U3,
    (∀ a u v i, Ok x → 3 ≤ i → a < i → (a = 0 → Top x) → (a ≠ 0 → 2 < a ∧ u < a) →
      AllRows i (enc3 x a u v i)) ∧
    (∀ a u v i, OkF x → 3 ≤ i → 2 < a → u < v → v < a → a < i → AllRows i (enc3 x a u v i))
  | .nil => ⟨fun _ _ _ i _ _ _ _ _ => allRows_nil i, fun _ _ _ i _ _ _ _ _ _ => allRows_nil i⟩
  | .child init k => by
    have hI := rows_enc3 init
    have hK := rows_enc3 k
    refine ⟨fun a u v i hok hi hai htop hctx => ?_, fun a u v i hok hi ha huv hva hai => ?_⟩
    · cases hok with
      | child hinit hk =>
        simp only [enc3]
        have hn : i ≤ i + size3 init := Nat.le_add_right _ _
        refine allRows_append (hI.1 a u v i hinit hi hai (fun h0 => ?_) hctx) ?_
        · cases htop h0 with
          | child hi' _ => exact hi'
        rw [length_enc3]
        refine allRows_cons ?_ ?_
        · by_cases h0 : a = 0
          · subst h0; exact rowAt_root (by omega)
          · exact rowAt_node (hctx h0).1 (by omega)
        · refine hK.1 _ _ _ _ hk (by omega) (by omega) (fun h => absurd h (by omega))
            (fun _ => ⟨by omega, by omega⟩)
    · cases hok with
      | root hl hk =>
        simp only [enc3]
        refine allRows_append (hI.2 a u v i hl hi ha huv hva hai) ?_
        rw [length_enc3]
        refine allRows_cons (rowAt_node ha (by omega)) ?_
        exact hK.1 _ _ _ _ hk (by omega) (by omega) (fun h => absurd h (by omega))
          (fun _ => ⟨by omega, by omega⟩)
  | .unit init l => by
    have hI := rows_enc3 init
    have hL := rows_enc3 l
    refine ⟨fun a u v i hok hi hai htop hctx => ?_, fun a u v i hok => by cases hok⟩
    cases hok with
    | unit hinit hl =>
      have ha0 : a ≠ 0 := fun h0 => by have := htop h0; cases this
      obtain ⟨ha2, hua⟩ := hctx ha0
      simp only [enc3]
      refine allRows_append (hI.1 a u v i hinit hi hai (fun h => absurd h ha0) hctx) ?_
      rw [length_enc3]
      refine allRows_cons (rowAt_unit hua (by omega)) ?_
      exact hL.2 _ _ _ _ hl (by omega) (by omega) hua (by omega) (by omega)
  | .tr init => by
    have hI := rows_enc3 init
    refine ⟨fun a u v i hok => (by cases hok), fun a u v i hok hi ha huv hva hai => ?_⟩
    cases hok with
    | tr hl =>
      simp only [enc3]
      refine allRows_append (hI.2 a u v i hl hi ha huv hva hai) ?_
      rw [length_enc3]
      exact allRows_cons (rowAt_tr huv hva (by omega)) (allRows_nil _)

/-- **Every whole-pattern tape is a valid BLP.** -/
theorem valid_pat3 {x : U3} (hx : Top x) : Valid (pat3 x) := by
  have hrows := (rows_enc3 x).1 0 0 0 3 hx.ok le_rfl (by norm_num) (fun _ => hx)
    (fun h => absurd rfl h)
  refine ⟨List.prefix_append _ _, fun p hp => ?_⟩
  unfold pat3 at hp ⊢
  by_cases h2 : p < base.length
  · rw [List.getElem_append_left h2]
    have : p < 2 := h2
    interval_cases p
    · exact ⟨by simp [base, Increasing], by simp [base], rfl, rfl, by simp [base, StepAllowed]⟩
    · exact ⟨by simp [base, Increasing], by simp [base], rfl, rfl, by simp [base, StepAllowed]⟩
  · rw [List.getElem_append_right (by omega)]
    have hb : base.length = 2 := rfl
    have hp' : p - base.length < (enc3 x 0 0 0 3).length := by simp at hp; omega
    have := hrows (p - base.length) hp'
    rwa [show 3 + (p - base.length) = p + 1 by omega] at this

/-! ### The Laver-F corollary -/

open LaverFBridge AppDyadicCritical AppDyadicOutputBound in
/-- **Hardy visibility in the dyadic algebra.** For every leveled table system the
Hardy function of the rank sits below one value of Laver's F. -/
theorem hardy_pow_le_F (S : FundSys) (dom : Dom S) (H : Leveled) {x : U3} (hx : Top x)
    (hB : t3 x < S.B) {m v : ℕ} (hm : 0 < m) (run : Computes (pat3 x) m v) :
    2 ^ hardy S.fs (t3 x) m ≤ sig H (uL (m + (pat3 x).length)) :=
  (Nat.pow_le_pow_right (by norm_num) (hardy_le_output S dom run x hx rfl hB)).trans
    (pow_output_le_F H (valid_pat3 hx) hm run)

open LaverFBridge AppDyadicCritical AppDyadicOutputBound in
/-- Under total Laver F: every ordinal of the region (below `φ(ω,0)`) is the rank of a valid
tape whose length plus input controls `2^(H_α(m))` by one entry of F. -/
theorem hardy_pow_le_F_of_rank (S : FundSys) (dom : Dom S)
    (h : ∀ k, ∃ n, evalL n (uL k) ≠ 2 ^ n) {α : Ordinal.{0}} (hα : α < veblen ω 0)
    (hB : α < S.B) :
    ∃ P : Pat, Valid P ∧ HasRankRaw P α ∧
      ∀ m, 0 < m → 2 ^ hardy S.fs α m ≤ sig (leveled_of_F h) (uL (m + P.length)) := by
  obtain ⟨x, hx, e⟩ := top_surjective α hα
  refine ⟨pat3 x, valid_pat3 hx, e ▸ raw_theorem_J3 hx, fun m hm => ?_⟩
  obtain ⟨v, run, _⟩ := total_of_F h (valid_pat3 hx) hm
  have := hardy_pow_le_F S dom (leveled_of_F h) hx (e ▸ hB) hm run
  rwa [e] at this

end LogicUnity.CrossRepo.HardyVisibility

#print axioms LogicUnity.CrossRepo.HardyVisibility.valid_pat3
#print axioms LogicUnity.CrossRepo.HardyVisibility.hardy_pow_le_F
#print axioms LogicUnity.CrossRepo.HardyVisibility.hardy_pow_le_F_of_rank
