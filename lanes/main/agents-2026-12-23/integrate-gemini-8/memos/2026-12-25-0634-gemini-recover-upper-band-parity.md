# Row 12 (`RECOVER`): All-`n` Laver-Table Parity Law and Unconditional Upper-Band Atlas Invariance

**Lean module**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverUpperBandParity.lean` (`LogicUnity.CrossRepo.GeminiRecoverUpperBandParity`)  
**Check**: `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverUpperBandParity.lean` — exit code `0`, zero warnings, zero `sorry`, zero `native_decide`, no import of `RoadFiniteProofOrder` [Lean].

## Main Theorems (exact Lean statements, all hypotheses)

```lean
theorem upperBandAtlas_eq_unconditional {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') {n : ℕ} (hn : 4 ≤ n) :
    UpperBandAtlas z n = UpperBandAtlas z' n

theorem separating_lt_gamma_sub_two_unconditional {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'} (z : Self ho) (z' : Self ho') {n : ℕ}
    (hn : 4 ≤ n) {x : Set.Iio o} (hx : sig z n x ∉ Atlas z' n) :
    x < gamma (universeAlgebra ho) z (n - 2)

theorem eighth_row_parity (n : ℕ) (hn : 4 ≤ n) :
    (Even n → FirstHit (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 2))) ∧
    (Odd n → FirstHit (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 1)))

theorem branchA_of_even {n : ℕ} (hn : 4 ≤ n) (heven : Even n) :
    value (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 2)) = 2 ^ n ∧
    value (2 ^ (n + 1)) (2 ^ (n - 2)) (2 ^ (n - 1)) = 2 ^ n

theorem branchB_of_odd {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) : ShiftMatches n
```

## Scope Verdict

This settles the claimed all-`n` Laver-table parity conjecture (`branchA_of_even` for all even `n ≥ 4`, `branchB_of_odd` for all odd `n ≥ 5`) and removes all finite Laver-table hypotheses from upper-band `[γ(n - 2), o)` atlas invariance (`upperBandAtlas_eq_unconditional`, `separating_lt_gamma_sub_two_unconditional`) for every `n ≥ 4`, settling part of Row 12 (`RECOVER`) rather than full `Atlas z n = Atlas z' n` [Lean].

## What Is Still Open

Full Row 12 (`RECOVER`: `Atlas z n = Atlas z' n` for all `n` and all strong movers `z, z'`) remains open on the lower band `x < γ(z, n - 2)` for `n ≥ 7` (stages `n ≤ 6` are already settled in `2026-12-24-2135-gemini-recover-stage-six.md`, and `[γ(n - 2), o)` is now unconditionally settled for all `n ≥ 4`) [Lean][source]. In particular, proving invariance on `[γ(n - 3), γ(n - 2))` or ruling out separating points below `γ(n - 2)` for `n ≥ 7` is open [conj].

## `#print axioms` Output (verbatim)

```text
'LogicUnity.CrossRepo.GeminiRecoverUpperBandParity.eighth_row_parity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUpperBandParity.quarter_sub_two_pow_parity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUpperBandParity.branchA_of_even' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUpperBandParity.forbidden_band_even' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUpperBandParity.branchB_of_odd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUpperBandParity.upperBandAtlas_eq_unconditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverUpperBandParity.separating_lt_gamma_sub_two_unconditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Proof Architecture (pure finite Laver-table algebra, all `[Lean]`)

1. **Upper-half shift & half-boundary law** (`value_upper_half_shift`, `firstHit_upper_half_shift`, `value_half_sub_two_pow`, `firstHit_half_sub_two_pow`): For `m ≥ 2`, `x ∈ [1, 2^(m-1)]`, `r ≥ 1`, `A_m(2^(m-1) + x, r) = 2^(m-1) + A_{m-1}(x, r)`, and `p_m(2^(m-1) - 2^j) = 2^(j+1)` with linear prefix up to `2^j` (`j ≤ m - 2`) [Lean].
2. **Eighth-row period dichotomy & alternating parity** (`firstHit_sub_three_dichotomy`, `eighth_row_parity`): In `A_n` (`n ≥ 4`), row `2^(n-3)` has period `p_n(2^(n-3)) ∈ {2^(n-2), 2^(n-1)}`. Because `A_n(2^(n-3), 2^(n-3)) = 2^(n-2)` iff `p_n(2^(n-3)) = 2^(n-1)`, left distributivity forces consecutive stages `n` and `n + 1` to alternate between `2^(n-2)` (even `n`, yielding `branchA_of_even`) and `2^(n-1)` (odd `n`) [Lean].
3. **Quarter-boundary parity law** (`quarter_sub_two_pow_parity`): For `n ≥ 5`, `k ≤ n - 3`, `c_k = 2^(n-2) - 2^k` in `A_n` satisfies: even `k` ⇒ `p_n(c_k) = 2^(k+2)`, `A_n(c_k, 2^(k+1)) = 2^(n-1)`, linear up to `2^k`; odd `k` ⇒ `p_n(c_k) ∣ 2^(k+1)`, `A_n(c_k, 2^(k-1) + 1) > 2^(n-1)`, linear up to `2^(k-1)` [Lean].
4. **Forbidden Band & Odd-`n` Branch B** (`forbidden_band_even`, `value_sub_four_diag_odd`, `branchB_of_odd`): For even `m ≥ 6`, backward induction on `y ∈ [2^(m-4), 2^(m-3))` from `c_{m-3} = 2^(m-3)` shows every entry `A_m(y, r)` avoids `(2^(m-3), 2^(m-1)]`. For odd `n ≥ 5` (`m = n + 1` even), this forbids `p_m(y) = 2^(n-2)` on `(2^(n-3), 2^(n-2))`, forcing `p_m(y) ∣ 2^(n-3)` and hence `A_{n+1}(2^(n-3), 2^(n-3)) = 2^(n-2)`. Steps 3–8 of `iterApp (value (2^(n+1))) (2^(n-3))` then follow from `quarter_sub_two_pow_parity`, `value_quarter_row`, LD `(5a)*(5a) = (4a)*(a*a) = 6a` with `p_m(5a) ∣ 4a`, and `value_half_sub_two_pow`, proving `ShiftMatches n` [Lean].
5. **Unconditional Upper-Band Invariance** (`upperBandAtlas_eq_unconditional`, `separating_lt_gamma_sub_two_unconditional`): Combines `branchA_of_even` + `upperBandAtlas_eq_branchA` (even `n ≥ 4`) and `branchB_of_odd` + `upperBandAtlas_eq_branchB` (odd `n ≥ 5`) [Lean].
