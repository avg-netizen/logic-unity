# RECOVER (Row 12): All-`n` Eighth-Row Period Laws and Upper-Band Branch Reduction

**Status**: DONE (`LogicUnity.CrossRepo.GeminiRecoverEighthPeriod` in `/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverEighthPeriod.lean`, verified with `/srv/vault/projects/gemini-mcp/bin/lean -j2`, exit code 0).

## Main Lean Statements (with all hypotheses) [Lean]

```lean
namespace LogicUnity.CrossRepo.GeminiRecoverEighthPeriod

theorem eighth_period_dichotomy {n : ℕ} (hn : 4 ≤ n) :
    FirstHit (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 2)) ∨
    FirstHit (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 1))

theorem eighth_self_iff_half_period {n : ℕ} (hn : 4 ≤ n) :
    FirstHit (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 1)) ↔
      value (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 3)) = 2 ^ (n - 2)

theorem eighth_self_iff_quarter_period {n : ℕ} (hn : 4 ≤ n) :
    FirstHit (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 2)) ↔
      value (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 3)) = 3 * 2 ^ (n - 2)

theorem no_consecutive_half_period_eighth {n : ℕ} (hn : 4 ≤ n)
    (hp : FirstHit (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 1))) :
    FirstHit (2 ^ (n + 1)) (2 ^ (n - 2)) (2 ^ (n - 1))

theorem eighth_next_step_and_three_eighths {n : ℕ} (hn : 5 ≤ n)
    (hp : FirstHit (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 1))) :
    value (2 ^ (n + 1)) (2 ^ (n - 2)) (2 ^ (n - 3)) = 3 * 2 ^ (n - 3) ∧
    FirstHit (2 ^ (n + 1)) (3 * 2 ^ (n - 3)) (2 ^ (n - 1)) ∧
    value (2 ^ (n + 1)) (3 * 2 ^ (n - 3)) (2 ^ (n - 3)) = 2 ^ (n - 1)

theorem shiftMatches_of_half_period_and_self {n : ℕ} (hn : 5 ≤ n)
    (hp : FirstHit (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 1)))
    (hself_next : value (2 ^ (n + 1)) (2 ^ (n - 3)) (2 ^ (n - 3)) = 2 ^ (n - 2)) :
    ShiftMatches n

theorem upperBandAtlas_eq_between_half_periods {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') {n : ℕ} (hn : 5 ≤ n)
    (hp_prev : FirstHit (2 ^ (n - 1)) (2 ^ (n - 4)) (2 ^ (n - 2)))
    (hp_next : FirstHit (2 ^ (n + 1)) (2 ^ (n - 2)) (2 ^ n)) :
    UpperBandAtlas z n = UpperBandAtlas z' n

theorem upperBandAtlas_eq_of_half_period_and_self {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') {n : ℕ} (hn : 5 ≤ n)
    (hp : FirstHit (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 1)))
    (hself_next : value (2 ^ (n + 1)) (2 ^ (n - 3)) (2 ^ (n - 3)) = 2 ^ (n - 2)) :
    UpperBandAtlas z n = UpperBandAtlas z' n
```

(Companion corollaries `dead_next_of_half_period`, `branchA_hypotheses_between_half_periods`, `separating_lt_gamma_sub_two_between_half_periods`, and `separating_lt_gamma_sub_two_of_half_period_and_self` are also proved in the same file [Lean].)

## Scope Verdict

This settles the claimed sub-question on all-`n` eighth-row period laws and reduces the finite Laver-table hypotheses of the upper-band `[γ(n-2), o)` invariance theorems from `GeminiRecoverUpperBand.lean`, settling part of Open Question #2 of Row 12 (`RECOVER`) while leaving the full parity law and the lower bands `x < γ(n-2)` open.

## What Is Still Open

1. **Converse eighth-row step (Even → Odd)** [conj]: Computation on `A_n` for `4 ≤ n ≤ 14` [computation] shows `FirstHit (2^n) (2^(n-3)) (2^(n-2))` for all even `n` and `FirstHit (2^n) (2^(n-3)) (2^(n-1))` for all odd `n` (exact alternation). We proved `Odd → Even` (`no_consecutive_half_period_eighth` [Lean]); proving `FirstHit (2^n) (2^(n-3)) (2^(n-2)) → FirstHit (2^(n+1)) (2^(n-2)) (2^n)` for all `n ≥ 4` remains open.
2. **Single self-application lift in Branch B** [conj]: For `n ≥ 5` with `FirstHit (2^n) (2^(n-3)) (2^(n-1))`, `shiftMatches_of_half_period_and_self` reduces `ShiftMatches n` (steps `2, 4, 8`) to the single entry `value (2^(n+1)) (2^(n-3)) (2^(n-3)) = 2^(n-2)` (observed for odd `n ∈ {5, 7, 9, 11, 13}` [computation]). Proving that `value (2^(n+1)) (2^(n-3)) (2^(n-3))` cannot be `5 * 2^(n-2)` (which would give `iterApp a 8 = 2^(n+1)`) remains open.
3. **Full Row 12 (`RECOVER`)** [source]: `Atlas z n = Atlas z' n` for all `n ≥ 7` on the lower band `x < γ(n-2)` remains open (`ROW-12-RECOVER.md`, `2026-12-25-0440-gemini-recover-upper-band.md`).

## Proof Mechanism (Summary)

- **Dichotomy & self-application** (`eighth_period_dichotomy`, `eighth_self_iff_half_period`, `eighth_self_iff_quarter_period` [Lean]): Projection `A_n → A_{n-1}` maps `a := 2^(n-3)` to the quarter-row of `A_{n-1}`, where `a *_{n-1} a = 2a`, forcing `p_n(a) ∈ {2a, 4a}` and `a *_n a ∈ {2a, 6a}`. Left distributivity gives `a *_n (2a) = (2a) *_n (2a) = 4a < 8a` whenever `a *_n a = 2a`, separating the two cases.
- **No consecutive half-period** (`no_consecutive_half_period_eighth` [Lean]): If both `p_n(a) = 4a` and `p_{n+1}(2a) = 8a`, then `pigeonhole_half_period` in `A_{n+1}` gives `(2a) *_{n+1} a = 3a`, `(2a) *_{n+1} (a+1) = 3a+1`, `(2a) *_{n+1} (2a) = 4a`, `(2a) *_{n+1} (4a) = 8a`. Row recurrence yields `p_{n+1}(3a) ∣ 4a`, so `(3a) *_{n+1} (4a) = 16a`. Meanwhile `a *_n (2a) = 4a` gives `a *_{n+1} (2a) ∈ {4a, 12a}`, so `(2a) *_{n+1} (a *_{n+1} (2a)) = 8a`, contradicting LD `((2a) *_{n+1} a) *_{n+1} ((2a) *_{n+1} (2a)) = (3a) *_{n+1} (4a) = 16a`.
- **Single-entry reduction of `ShiftMatches n`** (`eighth_next_step_and_three_eighths`, `shiftMatches_of_half_period_and_self` [Lean]): For `n ≥ 5` with `p_n(a) = 4a`, applying `no_consecutive_half_period_eighth` at `n - 1` and `live_at_sub_two_subset` at `n - 1` forces `p_n(2a + c) ≤ a` for all `1 ≤ c < 2a, c ≠ a`, hence `p_{n+1}(2a + c) ∣ 2a` by `period_next`. Induction yields `(2a) *_{n+1} a = 3a`; combined with `(2a) *_{n+1} (2a) = 12a` (`dead_next_of_half_period`), this forces `FirstHit (16a) (3a) (4a)` and `(3a) *_{n+1} a = 4a`. Finally, `(4a + c) *_{n+1} a = (4a) *_{n+1} (c *_{n+1} a)` for `1 ≤ c < 4a` drives `iterApp a` through `5a, 6a, 7a, 8a = 2^n` from the single entry `a *_{n+1} a = 2a`.

## Verbatim `#print axioms` Output [Lean]

```
'LogicUnity.CrossRepo.GeminiRecoverEighthPeriod.eighth_period_dichotomy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverEighthPeriod.eighth_self_iff_half_period' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverEighthPeriod.eighth_self_iff_quarter_period' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverEighthPeriod.no_consecutive_half_period_eighth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverEighthPeriod.dead_next_of_half_period' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverEighthPeriod.eighth_next_step_and_three_eighths' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverEighthPeriod.shiftMatches_of_half_period_and_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverEighthPeriod.branchA_hypotheses_between_half_periods' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverEighthPeriod.upperBandAtlas_eq_between_half_periods' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverEighthPeriod.separating_lt_gamma_sub_two_between_half_periods' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverEighthPeriod.upperBandAtlas_eq_of_half_period_and_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverEighthPeriod.separating_lt_gamma_sub_two_of_half_period_and_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
