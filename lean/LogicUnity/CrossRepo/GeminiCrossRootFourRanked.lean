import LogicUnity.CrossRepo.RoadCrossRootMainOpen
import LogicUnity.CrossRepo.RawShortRanked

/-!
# CROSS-ROOT: Unconditional resolution of `RoadCrossRoot.Open.FourRanked`

This module resolves `RoadCrossRoot.Open.FourRanked` (`RoadCrossRootMainOpen.lean` §3)
unconditionally in ZFC (without large-cardinal hypotheses) and determines the exact raw rank
of every tape in `Count.out4`.

## Main results

1. `short_patterns_rank_zero`: Every valid pattern whose rows all have length at most 4
   has raw rank `0` (`HasRankRaw P 0`), strengthening `RawShortRanked.short_patterns_ranked`.
2. `short_prefix_rank_zero_of_ne_succ` and `short_prefix_rank_one_of_succ`:
   Every valid pattern whose rows below the last row have length at most 4 has raw rank `1`
   if `Raw.case P = .successor`, and raw rank `0` otherwise (including Rule 4 `.limit` tapes).
3. `out4_rank_zero`: Every tape `P ∈ Count.out4` has exact raw rank `0` (`HasRankRaw P 0`).
4. `fourRanked`: `RoadCrossRoot.Open.FourRanked` holds unconditionally.
5. Consequences: every tape in `Count.out4` is a rank-0 valid 4-row tape outside `Wide.OrdA`,
   cannot have rank `ε₀` (`out4_not_eps0`), and halts under both `askB Wide.leafA` and `askF`.
-/

namespace LogicUnity.CrossRepo.GeminiCrossRootFourRanked

open Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawBLPWellFormed
open LogicUnity.CrossRepo.RawCallOrder (rawStep)
open LogicUnity.CrossRepo.RawMacroLeaves (Ranked)
open LogicUnity.CrossRepo.RawShortRanked (short_patterns_ranked short_prefix_ranked call_rows)
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Open (FourRanked search_known search_right)
open scoped Ordinal

/-! ## 1. Exact ranks for short patterns and one-row extensions -/

private theorem last_row_length_of_succ {P : Pat} (hc : Raw.case P = .successor) :
    ∃ r ∈ P, r.1.length = 5 := by
  unfold Raw.case at hc
  by_cases hlen : P.length = 2
  · simp [hlen] at hc
  · by_cases hcop : copied P = none
    · simp [hlen, hcop] at hc
    · simp only [hlen, hcop, ↓reduceIte, Raw.kind] at hc
      cases hlast : P.getLast? with
      | none => simp [hlast] at hc
      | some r =>
        obtain ⟨s, l⟩ := r
        rw [hlast] at hc
        dsimp only at hc
        split_ifs at hc with hlim hsucc
        exact ⟨(s, l), List.mem_of_getLast? hlast, hsucc.2⟩

private theorem last_row_length_of_limit {P : Pat} (hc : Raw.case P = .limit) :
    ∃ r ∈ P, r.1.length = 6 := by
  unfold Raw.case at hc
  by_cases hlen : P.length = 2
  · simp [hlen] at hc
  · by_cases hcop : copied P = none
    · simp [hlen, hcop] at hc
    · simp only [hlen, hcop, ↓reduceIte, Raw.kind] at hc
      cases hlast : P.getLast? with
      | none => simp [hlast] at hc
      | some r =>
        obtain ⟨s, l⟩ := r
        rw [hlast] at hc
        dsimp only at hc
        split_ifs at hc with hlim hsucc
        exact ⟨(s, l), List.mem_of_getLast? hlast, hlim.2.1⟩

/-- Any rank derivation for a valid pattern whose rows all have length `≤ 4` yields rank `0`. -/
theorem hasRankRaw_eq_zero_of_short {P : Pat} {α : Ordinal.{0}}
    (hr : HasRankRaw P α) (v : Valid P) (h : ∀ r ∈ P, r.1.length ≤ 4) : α = 0 := by
  induction hr with
  | zero _ => rfl
  | @del p _ hc _ ih =>
    have step : rawStep p 0 = some p.dropLast := by simp [rawStep, hc]
    exact ih (raw_call_valid v step) (fun r hr => h r (List.mem_of_mem_dropLast hr))
  | @succ p _ hc _ _ =>
    obtain ⟨r, hrP, hlen⟩ := last_row_length_of_succ hc
    have := h r hrP
    omega
  | @lim p _ _ hc _ _ _ =>
    obtain ⟨r, hrP, hlen⟩ := last_row_length_of_limit hc
    have := h r hrP
    omega
  | @trans p q _ hc hM _ ih =>
    have step : rawStep p 0 = some q := by simp [rawStep, hc, hM]
    have hdrop : ∀ r ∈ p.dropLast, r.1.length ≤ 4 :=
      fun r hr => h r (List.mem_of_mem_dropLast hr)
    exact ih (raw_call_valid v step) (call_rows v hdrop step)

/-- Every valid pattern whose rows all have at most 4 entries has exact raw rank `0`. -/
theorem short_patterns_rank_zero (P : Pat) (v : Valid P)
    (h : ∀ r ∈ P, r.1.length ≤ 4) : HasRankRaw P 0 := by
  obtain ⟨α, hr⟩ := short_patterns_ranked P v h
  exact hasRankRaw_eq_zero_of_short hr v h ▸ hr

/-- One arbitrary row on top of a short pattern: if it is not a `.successor` case, its rank is `0`. -/
theorem short_prefix_rank_zero_of_ne_succ (P : Pat) (v : Valid P)
    (h : ∀ r ∈ P.dropLast, r.1.length ≤ 4) (hne : Raw.case P ≠ .successor) :
    HasRankRaw P 0 := by
  obtain ⟨α, hr⟩ := short_prefix_ranked P v h
  have hα : α = 0 := by
    cases hr with
    | zero _ => rfl
    | del hc hr' =>
      have step : rawStep P 0 = some P.dropLast := by simp [rawStep, hc]
      exact hasRankRaw_eq_zero_of_short hr' (raw_call_valid v step) h
    | succ hc _ =>
      exact absurd hc hne
    | lim f q hc hq hr' =>
      have hf : ∀ m, f m = 0 := fun m => by
        have step : rawStep P m = some (q m) := by simp [rawStep, hc, hq m]
        exact hasRankRaw_eq_zero_of_short (hr' m) (raw_call_valid v step) (call_rows v h step)
      simp [hf]
    | trans hc hM hr' =>
      rename_i q
      have step : rawStep P 0 = some q := by simp [rawStep, hc, hM]
      exact hasRankRaw_eq_zero_of_short hr' (raw_call_valid v step) (call_rows v h step)
  exact hα ▸ hr

/-- One arbitrary row on top of a short pattern: if it is a `.successor` case, its rank is `1`. -/
theorem short_prefix_rank_one_of_succ (P : Pat) (v : Valid P)
    (h : ∀ r ∈ P.dropLast, r.1.length ≤ 4) (hsucc : Raw.case P = .successor) :
    HasRankRaw P 1 := by
  obtain ⟨α, hr⟩ := short_prefix_ranked P v h
  have hα : α = 1 := by
    cases hr with
    | zero hc => rw [hsucc] at hc; cases hc
    | del hc _ => rw [hsucc] at hc; cases hc
    | succ hc hr' =>
      have step : rawStep P 0 = some P.dropLast := by simp [rawStep, hc]
      have hβ := hasRankRaw_eq_zero_of_short hr' (raw_call_valid v step) h
      simp [hβ]
    | lim _ _ hc _ _ => rw [hsucc] at hc; cases hc
    | trans hc _ _ => rw [hsucc] at hc; cases hc
  exact hα ▸ hr

/-- Every valid pattern whose rows below the last row have at most 4 entries has rank `0` or `1`. -/
theorem short_prefix_rank_le_one (P : Pat) (v : Valid P)
    (h : ∀ r ∈ P.dropLast, r.1.length ≤ 4) : HasRankRaw P 0 ∨ HasRankRaw P 1 := by
  by_cases hsucc : Raw.case P = .successor
  · exact Or.inr (short_prefix_rank_one_of_succ P v h hsucc)
  · exact Or.inl (short_prefix_rank_zero_of_ne_succ P v h hsucc)

/-! ## 2. Exact ranks and resolution of `RoadCrossRoot.Open.FourRanked` -/

/-- Every tape in `Count.out4` has all rows below the last row of length at most 4. -/
theorem out4_dropLast_short {P : Pat} (hP : P ∈ Count.out4) :
    ∀ r ∈ P.dropLast, r.1.length ≤ 4 := by
  have hd : Count.out4.all (fun Q => Q.dropLast.all (fun r => decide (r.1.length ≤ 4))) = true := by
    decide
  have hQ := List.all_eq_true.mp hd P hP
  intro r hr
  exact of_decide_eq_true (List.all_eq_true.mp hQ r hr)

/-- Every tape in `Count.out4` falls under Rule 4 (`.limit`). -/
theorem out4_case_limit {P : Pat} (hP : P ∈ Count.out4) : Raw.case P = .limit := by
  have hd : Count.out4.all (fun Q => decide (Raw.case Q = .limit)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hd P hP)

/-- All four 4-row valid tapes in `Count.out4` have exact raw rank `0`. -/
theorem out4_rank_zero {P : Pat} (hP : P ∈ Count.out4) : HasRankRaw P 0 :=
  short_prefix_rank_zero_of_ne_succ P (Count.four_out hP).1 (out4_dropLast_short hP)
    (by rw [out4_case_limit hP]; decide)

/-- **Resolution of `RoadCrossRoot.Open.FourRanked`**: all four valid 4-row tapes
outside `Wide.OrdA` (`Count.out4`) are ranked, unconditionally in ZFC. -/
theorem fourRanked : FourRanked := fun _ hP _ => ⟨0, out4_rank_zero hP⟩

/-! ## 3. Corollaries for `OrdA`, `LeastEps0`, and search termination -/

/-- Every tape in `Count.out4` is a valid 4-row tape of exact rank `0` outside `Wide.OrdA`. -/
theorem out4_rank_zero_outside_OrdA {P : Pat} (hP : P ∈ Count.out4) :
    Valid P ∧ P.length = 4 ∧ HasRankRaw P 0 ∧ ¬ Wide.OrdA P :=
  let h := Count.four_out hP
  ⟨h.1, h.2.1, out4_rank_zero hP, h.2.2⟩

/-- None of the four tapes in `Count.out4` has rank `ε₀`. -/
theorem out4_not_eps0 {P : Pat} (hP : P ∈ Count.out4) : ¬ HasRankRaw P ε₀ := by
  intro hr
  have h0 : (0 : Ordinal.{0}) = ε₀ := hasRankRaw_unique (out4_rank_zero hP) hr
  exact (Ordinal.omega0_pos.trans (Ordinal.omega0_lt_epsilon 0)).ne h0

/-- Removing `Count.out4` from the `LeastEps0` verification obligation. -/
theorem leastEps0_iff_excluding_out4 :
    RoadCrossRoot.Open.LeastEps0 ↔
      ∀ P, Valid P → P.length ≤ 4 → P ∉ Count.out4 → ¬ HasRankRaw P ε₀ := by
  rw [RoadCrossRoot.Open.leastEps0_iff]
  refine ⟨fun h P v l _ => h P v l, fun h P v l => ?_⟩
  by_cases hP : P ∈ Count.out4
  · exact out4_not_eps0 hP
  · exact h P v l hP

/-- The `OrdA` search `askB Wide.leafA` halts on all four tapes in `Count.out4`, returning `false`. -/
theorem out4_askB_halts {P : Pat} (hP : P ∈ Count.out4) :
    ∃ N, ∀ k, N ≤ k → askB Wide.leafA k P = some false := by
  obtain ⟨N, hN⟩ := search_known (Count.four_out hP).1 (fourRanked P hP (Count.four_out hP).1)
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hN k hk)
  cases b with
  | false => exact hb
  | true => exact absurd ((search_right hb).mp rfl) (Count.four_out hP).2.2

/-- The `OrdZ` search `askF` halts on all four tapes in `Count.out4`. -/
theorem out4_askF_halts {P : Pat} (hP : P ∈ Count.out4) :
    ∃ N, ∀ k, N ≤ k → (askF k P).isSome = true :=
  (askF_halts (Count.four_out hP).1 (fourRanked P hP (Count.four_out hP).1)).up

end LogicUnity.CrossRepo.GeminiCrossRootFourRanked

#print axioms LogicUnity.CrossRepo.GeminiCrossRootFourRanked.short_patterns_rank_zero
#print axioms LogicUnity.CrossRepo.GeminiCrossRootFourRanked.short_prefix_rank_zero_of_ne_succ
#print axioms LogicUnity.CrossRepo.GeminiCrossRootFourRanked.short_prefix_rank_one_of_succ
#print axioms LogicUnity.CrossRepo.GeminiCrossRootFourRanked.short_prefix_rank_le_one
#print axioms LogicUnity.CrossRepo.GeminiCrossRootFourRanked.out4_rank_zero
#print axioms LogicUnity.CrossRepo.GeminiCrossRootFourRanked.fourRanked
#print axioms LogicUnity.CrossRepo.GeminiCrossRootFourRanked.out4_not_eps0
#print axioms LogicUnity.CrossRepo.GeminiCrossRootFourRanked.leastEps0_iff_excluding_out4
#print axioms LogicUnity.CrossRepo.GeminiCrossRootFourRanked.out4_askB_halts
#print axioms LogicUnity.CrossRepo.GeminiCrossRootFourRanked.out4_askF_halts
