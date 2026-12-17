import LogicUnity.CrossRepo.RoadmapStep

/-!
# DIAGONAL: Exact Period Characterization and Barrier Analysis for `RoadmapStep.test`

This module analyzes the one-step inequality from `ROADMAP.md` active target `DIAGONAL`:

    RoadmapStep.test M N  :=  actN N LTerm.gen (M - 1) < N

and its use in `RoadmapStep.sufficient`.

Main results (no `sorry`, no `native_decide`, standard axioms only):
1. `test_iff_period_ge`: for `0 < M` and `FirstHit (2 ^ N) (evalL N .gen) p`,
   `RoadmapStep.test M N ↔ 2 ^ M ≤ p`.
2. `test_mono_left`, `test_mono_right`, `test_implies_le`: monotonicity and trivial bound.
3. `period_le_pow_sub`, `test_gap_of_period_bound`: combining `AppDyadicCritical.period_next`
   with a single finite period bound `p₀ ≤ 2 ^ (N₀ - c)` enforces the uniform additive gap
   `M + c ≤ N` for every `N ≥ N₀` and `0 < M`.
4. Concrete low-level thresholds (kernel-checked via `eq_value_of_checkSource`, no `native_decide`):
   - `sep_uL2_iff_three_le`: `RoadmapStep.sep N (uL 2) ↔ 3 ≤ N`.
   - `test_three_iff_five_le`: `RoadmapStep.test 3 N ↔ 5 ≤ N`.
   - `test_lt_of_two_le` and `test_gap_two`: `M < N` for all `M ≥ 2`, and `M + 2 ≤ N` for `N ≥ 4`.
5. `sufficient_bounds` and `ftotal_of_sufficient`: any sequence `b : ℕ → ℕ` satisfying
   the hypotheses of `RoadmapStep.sufficient` satisfies `3 ≤ b 2`, `5 ≤ b 3`,
   `32 ≤ p_{b 4}(1)` (the `F(4)` period barrier already at `r = 4`), `b r < b (r + 1)`
   for all `r ≥ 2`, `b r + 2 ≤ b (r + 1)` for all `r ≥ 3`, and `AppReverseF.FTotal`.
-/

namespace LogicUnity.CrossRepo.DiagonalStepTest

open LogicUnity.CrossRepo RoadmapStep AppFiniteCriticalAction AppDyadicCritical
open LogicUnity.TrackA LaverFBridge Proofs.III25

/-! ## 1. Exact Period Characterization of `RoadmapStep.test` -/

theorem test_iff_eval_ne {M N : ℕ} :
    RoadmapStep.test M N ↔ evalL N (.dot .gen (dyadic (M - 1))) ≠ 2 ^ N := by
  unfold RoadmapStep.test actN
  exact ((not_congr (sigN_zero (N := N) (n := N) (.dot .gen (dyadic (M - 1))) le_rfl)).trans not_le).symm

theorem test_iff_period_ge {M N p : ℕ} (hM : 0 < M)
    (hp : FirstHit (2 ^ N) (evalL N .gen) p) :
    RoadmapStep.test M N ↔ 2 ^ M ≤ p := by
  rw [test_iff_eval_ne]
  have hzero := action_zero hp (M - 1)
  have hge := (evalL_range N .gen).1
  have hle := (evalL_range N .gen).2
  have hdvd := (topColumn_iff_periods_dvd _).mp (dyadic_top N) _ _ hge hle hp
  obtain ⟨t, _, hpt⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  change ¬ (evalL N (.dot .gen (dyadic (M - 1))) = 2 ^ N) ↔ 2 ^ M ≤ p
  rw [not_congr hzero, hpt]
  constructor
  · intro hndvd
    have hlt : M - 1 < t := by
      by_contra hge'
      exact hndvd (pow_dvd_pow 2 (by omega))
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega)
  · intro hle' hd
    have ht : t ≤ M - 1 :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_dvd (Nat.two_pow_pos _) hd)
    have hmt : M ≤ t := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle'
    omega

theorem test_implies_le {M N : ℕ} (hM : 0 < M) (ht : RoadmapStep.test M N) : M ≤ N := by
  obtain ⟨ag, al⟩ := evalL_range N .gen
  obtain ⟨p, hp⟩ := firstHit_any_row ag al
  have h1 : 2 ^ M ≤ p := (test_iff_period_ge hM hp).mp ht
  have h2 : p ≤ 2 ^ N :=
    Nat.le_of_dvd (Nat.two_pow_pos N) ((topColumn_iff_periods_dvd _).mp (dyadic_top N) _ _ ag al hp)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h1.trans h2)

theorem test_mono_left {M' M N : ℕ} (hM' : 0 < M') (hle : M' ≤ M)
    (ht : RoadmapStep.test M N) : RoadmapStep.test M' N := by
  obtain ⟨ag, al⟩ := evalL_range N .gen
  obtain ⟨p, hp⟩ := firstHit_any_row ag al
  have hM : 0 < M := lt_of_lt_of_le hM' hle
  refine (test_iff_period_ge hM' hp).mpr ?_
  exact (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hle).trans ((test_iff_period_ge hM hp).mp ht)

theorem sep_mono_level {a : LTerm} {N N' : ℕ} (hle : N ≤ N')
    (hs : RoadmapStep.sep N a) : RoadmapStep.sep N' a := by
  rw [sep_iff] at hs ⊢
  rw [sigN_project hle] at hs
  by_contra hge
  push Not at hge
  have hmin : min N (sigN N' a) = N := min_eq_left (hle.trans hge)
  rw [hmin] at hs
  exact lt_irrefl N hs

theorem test_mono_right {M N N' : ℕ} (hle : N ≤ N')
    (ht : RoadmapStep.test M N) : RoadmapStep.test M N' := by
  have hs : RoadmapStep.sep N (.dot .gen (dyadic (M - 1))) := test_iff_eval_ne.mp ht
  exact test_iff_eval_ne.mpr (sep_mono_level hle hs)

/-! ## 2. Uniform Additive Gap from `period_next` -/

theorem period_le_pow_sub {N₀ c : ℕ} (hc : c ≤ N₀)
    (h0 : ∀ p₀, FirstHit (2 ^ N₀) (evalL N₀ .gen) p₀ → p₀ ≤ 2 ^ (N₀ - c)) :
    ∀ {N p : ℕ}, N₀ ≤ N → FirstHit (2 ^ N) (evalL N .gen) p → p ≤ 2 ^ (N - c) := by
  intro N p hle hp
  induction N, hle using Nat.le_induction generalizing p with
  | base => exact h0 p hp
  | succ n hn ih =>
    obtain ⟨ag, al⟩ := evalL_range n .gen
    obtain ⟨pn, hpn⟩ := firstHit_any_row ag al
    have hnext : p ≤ 2 * pn := period_next hpn hp
    have hprev : pn ≤ 2 ^ (n - c) := ih hpn
    have hsub : n + 1 - c = (n - c) + 1 := by omega
    rw [hsub, pow_succ, Nat.mul_comm]
    exact hnext.trans (Nat.mul_le_mul_left 2 hprev)

theorem test_gap_of_period_bound {N₀ c M N : ℕ} (hc : c ≤ N₀) (hM : 0 < M) (hN : N₀ ≤ N)
    (h0 : ∀ p₀, FirstHit (2 ^ N₀) (evalL N₀ .gen) p₀ → p₀ ≤ 2 ^ (N₀ - c))
    (ht : RoadmapStep.test M N) : M + c ≤ N := by
  obtain ⟨ag, al⟩ := evalL_range N .gen
  obtain ⟨p, hp⟩ := firstHit_any_row ag al
  have h1 : 2 ^ M ≤ p := (test_iff_period_ge hM hp).mp ht
  have h2 : p ≤ 2 ^ (N - c) := period_le_pow_sub hc h0 hN hp
  have h3 : M ≤ N - c := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h1.trans h2)
  omega

/-! ## 3. Verified `SourceTable` Checker and Exact Thresholds -/

private theorem eq_value_of_sound (N : ℕ) (tbl : ℕ → ℕ → ℕ)
    (htop : ∀ b, 0 < b → b ≤ N → tbl N b = b)
    (hfirst : ∀ a, 0 < a → a < N → tbl a 1 = a + 1)
    (hnext : ∀ a b, 0 < a → a < N → 0 < b → b < N → tbl a (b + 1) = tbl (tbl a b) (a + 1)) :
    ∀ d a b, N - a ≤ d → 0 < a → a ≤ N → 0 < b → b ≤ N → tbl a b = value N a b
  | 0, a, b, hd, ha, haN, hb, hbN => by
    have haE : a = N := by omega
    rw [haE, htop b hb hbN, (value_source N).top hb hbN]
  | d + 1, a, b, hd, ha, haN, hb, hbN => by
    by_cases haE : a = N
    · rw [haE, htop b hb hbN, (value_source N).top hb hbN]
    · have haLt : a < N := lt_of_le_of_ne haN haE
      induction b with
      | zero => omega
      | succ b' ih =>
        by_cases hb0 : b' = 0
        · subst hb0
          rw [hfirst a ha haLt, (value_source N).first ha haLt]
        · have hb'pos : 0 < b' := by omega
          have hb'lt : b' < N := by omega
          have h1 := ih hb'pos hb'lt.le
          have ⟨hvp, hvl, hvg⟩ := value_range ha haN hb'pos hb'lt.le
          have hgt : a < value N a b' := hvg haLt
          have h2 := eq_value_of_sound N tbl htop hfirst hnext d (value N a b') (a + 1)
            (by omega) hvp hvl (by omega) (by omega)
          rw [hnext a b' ha haLt hb'pos hb'lt, h1, h2, (value_source N).next ha haLt hb'pos hb'lt]

private def checkSource (N : ℕ) (tbl : ℕ → ℕ → ℕ) : Bool :=
  (List.range N).all fun bi =>
    let b := bi + 1
    decide (tbl N b = b) &&
    (List.range (N - 1)).all fun ai =>
      let a := ai + 1
      decide (tbl a 1 = a + 1) &&
      (if b < N then decide (tbl a (b + 1) = tbl (tbl a b) (a + 1)) else true)

private theorem eq_value_of_checkSource (N : ℕ) (tbl : ℕ → ℕ → ℕ)
    (hc : checkSource N tbl = true) :
    ∀ {a b}, 0 < a → a ≤ N → 0 < b → b ≤ N → tbl a b = value N a b := by
  have htop : ∀ b, 0 < b → b ≤ N → tbl N b = b := by
    intro b hb hbN
    have hmem : b - 1 ∈ List.range N := List.mem_range.mpr (by omega)
    have h1 := List.all_eq_true.mp hc (b - 1) hmem
    have hsub : b - 1 + 1 = b := by omega
    simp only [hsub, Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1.1
  have hfirst : ∀ a, 0 < a → a < N → tbl a 1 = a + 1 := by
    intro a ha haN
    have hmemB : 0 ∈ List.range N := List.mem_range.mpr (by omega)
    have h1 := List.all_eq_true.mp hc 0 hmemB
    simp only [Bool.and_eq_true, List.all_eq_true] at h1
    have hmemA : a - 1 ∈ List.range (N - 1) := List.mem_range.mpr (by omega)
    have h2 := h1.2 (a - 1) hmemA
    have hsub : a - 1 + 1 = a := by omega
    simp only [hsub, decide_eq_true_eq] at h2
    exact h2.1
  have hnext : ∀ a b, 0 < a → a < N → 0 < b → b < N → tbl a (b + 1) = tbl (tbl a b) (a + 1) := by
    intro a b ha haN hb hbN
    have hmemB : b - 1 ∈ List.range N := List.mem_range.mpr (by omega)
    have h1 := List.all_eq_true.mp hc (b - 1) hmemB
    simp only [Bool.and_eq_true, List.all_eq_true] at h1
    have hmemA : a - 1 ∈ List.range (N - 1) := List.mem_range.mpr (by omega)
    have h2 := h1.2 (a - 1) hmemA
    have hsubA : a - 1 + 1 = a := by omega
    have hsubB : b - 1 + 1 = b := by omega
    simp only [hsubA, hsubB, hbN, ↓reduceIte, decide_eq_true_eq] at h2
    exact h2.2
  intro a b ha haN hb hbN
  exact eq_value_of_sound N tbl htop hfirst hnext (N - a) a b le_rfl ha haN hb hbN

private def tblLookup (rows : List (List ℕ)) (a b : ℕ) : ℕ :=
  (rows.getD (a - 1) []).getD (b - 1) 0

private def rows4 : List (List ℕ) :=
  [[2, 4, 2, 4], [3, 4, 3, 4], [4, 4, 4, 4], [1, 2, 3, 4]]

private def rows8 : List (List ℕ) :=
  [[2, 4, 6, 8, 2, 4, 6, 8], [3, 4, 7, 8, 3, 4, 7, 8], [4, 8, 4, 8, 4, 8, 4, 8],
   [5, 6, 7, 8, 5, 6, 7, 8], [6, 8, 6, 8, 6, 8, 6, 8], [7, 8, 7, 8, 7, 8, 7, 8],
   [8, 8, 8, 8, 8, 8, 8, 8], [1, 2, 3, 4, 5, 6, 7, 8]]

private def rows16 : List (List ℕ) :=
  [[2, 12, 14, 16, 2, 12, 14, 16, 2, 12, 14, 16, 2, 12, 14, 16],
   [3, 12, 15, 16, 3, 12, 15, 16, 3, 12, 15, 16, 3, 12, 15, 16],
   [4, 8, 12, 16, 4, 8, 12, 16, 4, 8, 12, 16, 4, 8, 12, 16],
   [5, 6, 7, 8, 13, 14, 15, 16, 5, 6, 7, 8, 13, 14, 15, 16],
   [6, 8, 14, 16, 6, 8, 14, 16, 6, 8, 14, 16, 6, 8, 14, 16],
   [7, 8, 15, 16, 7, 8, 15, 16, 7, 8, 15, 16, 7, 8, 15, 16],
   [8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16, 8, 16],
   [9, 10, 11, 12, 13, 14, 15, 16, 9, 10, 11, 12, 13, 14, 15, 16],
   [10, 12, 14, 16, 10, 12, 14, 16, 10, 12, 14, 16, 10, 12, 14, 16],
   [11, 12, 15, 16, 11, 12, 15, 16, 11, 12, 15, 16, 11, 12, 15, 16],
   [12, 16, 12, 16, 12, 16, 12, 16, 12, 16, 12, 16, 12, 16, 12, 16],
   [13, 14, 15, 16, 13, 14, 15, 16, 13, 14, 15, 16, 13, 14, 15, 16],
   [14, 16, 14, 16, 14, 16, 14, 16, 14, 16, 14, 16, 14, 16, 14, 16],
   [15, 16, 15, 16, 15, 16, 15, 16, 15, 16, 15, 16, 15, 16, 15, 16],
   [16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16],
   [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]]

private def rows32 : List (List ℕ) :=
  [[2, 12, 14, 16, 18, 28, 30, 32, 2, 12, 14, 16, 18, 28, 30, 32, 2, 12, 14, 16, 18, 28, 30, 32, 2, 12, 14, 16, 18, 28, 30, 32],
   [3, 12, 15, 16, 19, 28, 31, 32, 3, 12, 15, 16, 19, 28, 31, 32, 3, 12, 15, 16, 19, 28, 31, 32, 3, 12, 15, 16, 19, 28, 31, 32],
   [4, 8, 12, 16, 20, 24, 28, 32, 4, 8, 12, 16, 20, 24, 28, 32, 4, 8, 12, 16, 20, 24, 28, 32, 4, 8, 12, 16, 20, 24, 28, 32],
   [5, 6, 7, 8, 13, 14, 15, 16, 21, 22, 23, 24, 29, 30, 31, 32, 5, 6, 7, 8, 13, 14, 15, 16, 21, 22, 23, 24, 29, 30, 31, 32],
   [6, 24, 30, 32, 6, 24, 30, 32, 6, 24, 30, 32, 6, 24, 30, 32, 6, 24, 30, 32, 6, 24, 30, 32, 6, 24, 30, 32, 6, 24, 30, 32],
   [7, 24, 31, 32, 7, 24, 31, 32, 7, 24, 31, 32, 7, 24, 31, 32, 7, 24, 31, 32, 7, 24, 31, 32, 7, 24, 31, 32, 7, 24, 31, 32],
   [8, 16, 24, 32, 8, 16, 24, 32, 8, 16, 24, 32, 8, 16, 24, 32, 8, 16, 24, 32, 8, 16, 24, 32, 8, 16, 24, 32, 8, 16, 24, 32],
   [9, 10, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28, 29, 30, 31, 32, 9, 10, 11, 12, 13, 14, 15, 16, 25, 26, 27, 28, 29, 30, 31, 32],
   [10, 28, 30, 32, 10, 28, 30, 32, 10, 28, 30, 32, 10, 28, 30, 32, 10, 28, 30, 32, 10, 28, 30, 32, 10, 28, 30, 32, 10, 28, 30, 32],
   [11, 28, 31, 32, 11, 28, 31, 32, 11, 28, 31, 32, 11, 28, 31, 32, 11, 28, 31, 32, 11, 28, 31, 32, 11, 28, 31, 32, 11, 28, 31, 32],
   [12, 16, 28, 32, 12, 16, 28, 32, 12, 16, 28, 32, 12, 16, 28, 32, 12, 16, 28, 32, 12, 16, 28, 32, 12, 16, 28, 32, 12, 16, 28, 32],
   [13, 14, 15, 16, 29, 30, 31, 32, 13, 14, 15, 16, 29, 30, 31, 32, 13, 14, 15, 16, 29, 30, 31, 32, 13, 14, 15, 16, 29, 30, 31, 32],
   [14, 16, 30, 32, 14, 16, 30, 32, 14, 16, 30, 32, 14, 16, 30, 32, 14, 16, 30, 32, 14, 16, 30, 32, 14, 16, 30, 32, 14, 16, 30, 32],
   [15, 16, 31, 32, 15, 16, 31, 32, 15, 16, 31, 32, 15, 16, 31, 32, 15, 16, 31, 32, 15, 16, 31, 32, 15, 16, 31, 32, 15, 16, 31, 32],
   [16, 32, 16, 32, 16, 32, 16, 32, 16, 32, 16, 32, 16, 32, 16, 32, 16, 32, 16, 32, 16, 32, 16, 32, 16, 32, 16, 32, 16, 32, 16, 32],
   [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32],
   [18, 28, 30, 32, 18, 28, 30, 32, 18, 28, 30, 32, 18, 28, 30, 32, 18, 28, 30, 32, 18, 28, 30, 32, 18, 28, 30, 32, 18, 28, 30, 32],
   [19, 28, 31, 32, 19, 28, 31, 32, 19, 28, 31, 32, 19, 28, 31, 32, 19, 28, 31, 32, 19, 28, 31, 32, 19, 28, 31, 32, 19, 28, 31, 32],
   [20, 24, 28, 32, 20, 24, 28, 32, 20, 24, 28, 32, 20, 24, 28, 32, 20, 24, 28, 32, 20, 24, 28, 32, 20, 24, 28, 32, 20, 24, 28, 32],
   [21, 22, 23, 24, 29, 30, 31, 32, 21, 22, 23, 24, 29, 30, 31, 32, 21, 22, 23, 24, 29, 30, 31, 32, 21, 22, 23, 24, 29, 30, 31, 32],
   [22, 24, 30, 32, 22, 24, 30, 32, 22, 24, 30, 32, 22, 24, 30, 32, 22, 24, 30, 32, 22, 24, 30, 32, 22, 24, 30, 32, 22, 24, 30, 32],
   [23, 24, 31, 32, 23, 24, 31, 32, 23, 24, 31, 32, 23, 24, 31, 32, 23, 24, 31, 32, 23, 24, 31, 32, 23, 24, 31, 32, 23, 24, 31, 32],
   [24, 32, 24, 32, 24, 32, 24, 32, 24, 32, 24, 32, 24, 32, 24, 32, 24, 32, 24, 32, 24, 32, 24, 32, 24, 32, 24, 32, 24, 32, 24, 32],
   [25, 26, 27, 28, 29, 30, 31, 32, 25, 26, 27, 28, 29, 30, 31, 32, 25, 26, 27, 28, 29, 30, 31, 32, 25, 26, 27, 28, 29, 30, 31, 32],
   [26, 28, 30, 32, 26, 28, 30, 32, 26, 28, 30, 32, 26, 28, 30, 32, 26, 28, 30, 32, 26, 28, 30, 32, 26, 28, 30, 32, 26, 28, 30, 32],
   [27, 28, 31, 32, 27, 28, 31, 32, 27, 28, 31, 32, 27, 28, 31, 32, 27, 28, 31, 32, 27, 28, 31, 32, 27, 28, 31, 32, 27, 28, 31, 32],
   [28, 32, 28, 32, 28, 32, 28, 32, 28, 32, 28, 32, 28, 32, 28, 32, 28, 32, 28, 32, 28, 32, 28, 32, 28, 32, 28, 32, 28, 32, 28, 32],
   [29, 30, 31, 32, 29, 30, 31, 32, 29, 30, 31, 32, 29, 30, 31, 32, 29, 30, 31, 32, 29, 30, 31, 32, 29, 30, 31, 32, 29, 30, 31, 32],
   [30, 32, 30, 32, 30, 32, 30, 32, 30, 32, 30, 32, 30, 32, 30, 32, 30, 32, 30, 32, 30, 32, 30, 32, 30, 32, 30, 32, 30, 32, 30, 32],
   [31, 32, 31, 32, 31, 32, 31, 32, 31, 32, 31, 32, 31, 32, 31, 32, 31, 32, 31, 32, 31, 32, 31, 32, 31, 32, 31, 32, 31, 32, 31, 32],
   [32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32, 32],
   [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]]

theorem value_4_eq : ∀ {a b}, 0 < a → a ≤ 4 → 0 < b → b ≤ 4 →
    tblLookup rows4 a b = value 4 a b :=
  eq_value_of_checkSource 4 (tblLookup rows4) (by decide)

theorem value_8_eq : ∀ {a b}, 0 < a → a ≤ 8 → 0 < b → b ≤ 8 →
    tblLookup rows8 a b = value 8 a b :=
  eq_value_of_checkSource 8 (tblLookup rows8) (by decide)

theorem value_16_eq : ∀ {a b}, 0 < a → a ≤ 16 → 0 < b → b ≤ 16 →
    tblLookup rows16 a b = value 16 a b :=
  eq_value_of_checkSource 16 (tblLookup rows16) (by decide)

theorem value_32_eq : ∀ {a b}, 0 < a → a ≤ 32 → 0 < b → b ≤ 32 →
    tblLookup rows32 a b = value 32 a b :=
  eq_value_of_checkSource 32 (tblLookup rows32) (by decide)

theorem evalL_uL1_two : evalL 2 (uL 1) = 2 := by
  change value 4 1 1 = 2
  rw [← value_4_eq (by decide) (by decide) (by decide) (by decide)]
  decide

theorem evalL_uL2_zero : evalL 0 (uL 2) = 1 := by
  change value 1 1 (value 1 1 1) = 1
  have h1 : value 1 1 1 = 1 := (value_source 1).top (by decide) (by decide)
  rw [h1, h1]

theorem evalL_uL2_one : evalL 1 (uL 2) = 2 := by
  change value 2 1 (value 2 1 1) = 2
  have h1 : value 2 1 1 = 2 := (value_source 2).first (by decide) (by decide)
  rw [h1]
  have h2 : value 2 1 2 = value 2 (value 2 1 1) 2 :=
    (value_source 2).next (by decide) (by decide) (by decide) (by decide)
  rw [h2, h1, (value_source 2).top (by decide) (by decide)]

theorem evalL_uL2_two : evalL 2 (uL 2) = 4 := by
  change value 4 1 (value 4 1 1) = 4
  have h1 : value 4 1 1 = 2 := by
    rw [← value_4_eq (by decide) (by decide) (by decide) (by decide)]
    decide
  rw [h1, ← value_4_eq (by decide) (by decide) (by decide) (by decide)]
  decide

theorem evalL_uL2_three : evalL 3 (uL 2) = 4 := by
  change value 8 1 (value 8 1 1) = 4
  have h1 : value 8 1 1 = 2 := by
    rw [← value_8_eq (by decide) (by decide) (by decide) (by decide)]
    decide
  rw [h1, ← value_8_eq (by decide) (by decide) (by decide) (by decide)]
  decide

theorem sep_uL2_iff_three_le (N : ℕ) : RoadmapStep.sep N (uL 2) ↔ 3 ≤ N := by
  constructor
  · intro hs
    by_contra hlt
    push Not at hlt
    interval_cases N
    · exact hs (by change evalL 0 (uL 2) = 1; exact evalL_uL2_zero)
    · exact hs (by change evalL 1 (uL 2) = 2; exact evalL_uL2_one)
    · exact hs (by change evalL 2 (uL 2) = 4; exact evalL_uL2_two)
  · intro hle
    exact sep_mono_level hle (by change evalL 3 (uL 2) ≠ 8; rw [evalL_uL2_three]; decide)

theorem evalL_gen_d1_two : evalL 2 (.dot .gen (dyadic 1)) = 4 := by
  change value 4 1 (evalL 2 (dyadic 1)) = 4
  rw [dyadic_eval, positiveResidue_identity (by decide) (by decide)]
  rw [← value_4_eq (by decide) (by decide) (by decide) (by decide)]
  decide

theorem evalL_gen_d2_four : evalL 4 (.dot .gen (dyadic 2)) = 16 := by
  change value 16 1 (evalL 4 (dyadic 2)) = 16
  rw [dyadic_eval, positiveResidue_identity (by decide) (by decide)]
  rw [← value_16_eq (by decide) (by decide) (by decide) (by decide)]
  decide

theorem evalL_gen_d2_five : evalL 5 (.dot .gen (dyadic 2)) = 16 := by
  change value 32 1 (evalL 5 (dyadic 2)) = 16
  rw [dyadic_eval, positiveResidue_identity (by decide) (by decide)]
  rw [← value_32_eq (by decide) (by decide) (by decide) (by decide)]
  decide

theorem test_three_five : RoadmapStep.test 3 5 := by
  rw [test_iff_eval_ne]
  change evalL 5 (.dot .gen (dyadic 2)) ≠ 32
  rw [evalL_gen_d2_five]
  decide

theorem not_test_three_four : ¬ RoadmapStep.test 3 4 := by
  rw [test_iff_eval_ne]
  push Not
  change evalL 4 (.dot .gen (dyadic 2)) = 16
  exact evalL_gen_d2_four

theorem test_three_iff_five_le (N : ℕ) : RoadmapStep.test 3 N ↔ 5 ≤ N := by
  constructor
  · intro ht
    by_contra hlt
    push Not at hlt
    exact not_test_three_four (test_mono_right (by omega) ht)
  · intro hle
    exact test_mono_right hle test_three_five

theorem period_le_of_eval_eq {N k p : ℕ}
    (hp : FirstHit (2 ^ N) (evalL N .gen) p)
    (heq : evalL N (.dot .gen (dyadic k)) = 2 ^ N) : p ≤ 2 ^ k := by
  have hd := (action_zero hp k).mp heq
  exact Nat.le_of_dvd (Nat.two_pow_pos k) hd

theorem period_bound_2 : ∀ p, FirstHit (2 ^ 2) (evalL 2 .gen) p → p ≤ 2 ^ (2 - 1) := by
  intro p hp
  exact period_le_of_eval_eq hp evalL_gen_d1_two

theorem period_bound_4 : ∀ p, FirstHit (2 ^ 4) (evalL 4 .gen) p → p ≤ 2 ^ (4 - 2) := by
  intro p hp
  exact period_le_of_eval_eq hp evalL_gen_d2_four

theorem test_gap_one {M N : ℕ} (hM : 0 < M) (hN : 2 ≤ N)
    (ht : RoadmapStep.test M N) : M + 1 ≤ N :=
  test_gap_of_period_bound (by decide) hM hN period_bound_2 ht

theorem test_lt_of_two_le {M N : ℕ} (hM : 2 ≤ M)
    (ht : RoadmapStep.test M N) : M < N := by
  have hMN : M ≤ N := test_implies_le (by omega) ht
  have h1 : M + 1 ≤ N := test_gap_one (by omega) (by omega) ht
  omega

theorem test_gap_two {M N : ℕ} (hM : 0 < M) (hN : 4 ≤ N)
    (ht : RoadmapStep.test M N) : M + 2 ≤ N :=
  test_gap_of_period_bound (by decide) hM hN period_bound_4 ht

/-! ## 4. Consequences for Any Sequence Passing `RoadmapStep.sufficient` -/

theorem sufficient_bounds {b : ℕ → ℕ}
    (init : RoadmapStep.sep (b 2) (uL 2))
    (step : ∀ r ≥ 2, RoadmapStep.test (b r) (b (r + 1))) :
    3 ≤ b 2 ∧
    5 ≤ b 3 ∧
    (∀ p, FirstHit (2 ^ (b 4)) (evalL (b 4) .gen) p → 32 ≤ p) ∧
    (∀ r ≥ 2, b r < b (r + 1)) ∧
    (∀ r ≥ 3, b r + 2 ≤ b (r + 1)) := by
  have h2 : 3 ≤ b 2 := (sep_uL2_iff_three_le (b 2)).mp init
  have h3test : RoadmapStep.test 3 (b 3) :=
    test_mono_left (by decide) h2 (step 2 le_rfl)
  have h3 : 5 ≤ b 3 := (test_three_iff_five_le (b 3)).mp h3test
  have h4p : ∀ p, FirstHit (2 ^ (b 4)) (evalL (b 4) .gen) p → 32 ≤ p := by
    intro p hp
    have h5test : RoadmapStep.test 5 (b 4) :=
      test_mono_left (by decide) h3 (step 3 (by decide))
    exact (test_iff_period_ge (by decide) hp).mp h5test
  have hstep_le : ∀ m ≥ 2, 3 ≤ b m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact h2
    | succ j hj ihj =>
      exact ihj.trans (test_lt_of_two_le (by omega) (step j hj)).le
  have hinc : ∀ r ≥ 2, b r < b (r + 1) := by
    intro r hr
    have hbr : 3 ≤ b r := hstep_le r hr
    exact test_lt_of_two_le (by omega) (step r hr)
  have hge3 : ∀ r ≥ 3, 5 ≤ b r := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => exact h3
    | succ k hk ih =>
      exact ih.trans (hinc k (by omega)).le
  have hgap2 : ∀ r ≥ 3, b r + 2 ≤ b (r + 1) := by
    intro r hr
    have hbr : 5 ≤ b r := hge3 r hr
    have hbr1 : 5 ≤ b (r + 1) := hge3 (r + 1) (by omega)
    exact test_gap_two (by omega) (by omega) (step r (by omega))
  exact ⟨h2, h3, h4p, hinc, hgap2⟩

theorem ftotal_of_sufficient {b : ℕ → ℕ}
    (init : RoadmapStep.sep (b 2) (uL 2))
    (step : ∀ r ≥ 2, RoadmapStep.test (b r) (b (r + 1))) :
    AppReverseF.FTotal := by
  intro k
  by_cases hk : k < 2
  · refine ⟨2, ?_⟩
    interval_cases k
    · change evalL 2 .gen ≠ 4; change (1 : ℕ) ≠ 4; decide
    · change evalL 2 (uL 1) ≠ 4; rw [evalL_uL1_two]; decide
  · exact ⟨b k, sufficient b init step k (by omega)⟩

end LogicUnity.CrossRepo.DiagonalStepTest

#print axioms LogicUnity.CrossRepo.DiagonalStepTest.test_iff_period_ge
#print axioms LogicUnity.CrossRepo.DiagonalStepTest.test_implies_le
#print axioms LogicUnity.CrossRepo.DiagonalStepTest.test_mono_left
#print axioms LogicUnity.CrossRepo.DiagonalStepTest.test_mono_right
#print axioms LogicUnity.CrossRepo.DiagonalStepTest.period_le_pow_sub
#print axioms LogicUnity.CrossRepo.DiagonalStepTest.test_gap_of_period_bound
#print axioms LogicUnity.CrossRepo.DiagonalStepTest.sep_uL2_iff_three_le
#print axioms LogicUnity.CrossRepo.DiagonalStepTest.test_three_iff_five_le
#print axioms LogicUnity.CrossRepo.DiagonalStepTest.test_lt_of_two_le
#print axioms LogicUnity.CrossRepo.DiagonalStepTest.test_gap_two
#print axioms LogicUnity.CrossRepo.DiagonalStepTest.sufficient_bounds
#print axioms LogicUnity.CrossRepo.DiagonalStepTest.ftotal_of_sufficient
