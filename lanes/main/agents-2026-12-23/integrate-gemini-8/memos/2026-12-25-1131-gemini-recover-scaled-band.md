# Row 12 (`RECOVER`): General All-`(n, m, r)` Scaled-Band Atlas Reduction, All-`n ≥ 7` Third-Band Divisibility, and Unconditional Stage-9 `[γ 6, o)` Invariance

**Status**: DONE — `/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverScaledBand.lean` (`LogicUnity.CrossRepo.GeminiRecoverScaledBand`, importing only `LogicUnity.CrossRepo.GeminiRecoverAtlasBridge`) compiled with `/srv/vault/projects/gemini-mcp/bin/lean -j2` (exit code 0, zero errors, zero warnings, no `sorry`, no `native_decide`) `[Lean]`.  
**Claim**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-25-1131-gemini-recover-scaled-band.md` (`DONE`).

## Exact Lean Statements of the Main Theorems (All Hypotheses) `[Lean]`

With `universe u v`, `{o : Ordinal.{u}} {ho : IsSuccPrelimit o}`, `{o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}`, and `BandAtlas z n m := { s : Signature n | ∃ x : Set.Iio o, gamma (universeAlgebra ho) z m ≤ x ∧ sig z n x = s }`:

```lean
theorem scaledBandAtlas_eq_of_atlas_eq (z : Self ho) (z' : Self ho') {n m r : ℕ}
    (hrm : r ≤ m) (hmn : m < n)
    (hdiv : ∀ a, 0 < a → a ≤ 2 ^ n → value (2 ^ n) a (2 ^ m) < 2 ^ n → 2 ^ r ∣ a)
    (hiter : ∀ j, 1 ≤ j → j < 2 ^ (n - r) →
      value (2 ^ (n + 1)) (j * 2 ^ r) (2 ^ r) = (j + 1) * 2 ^ r)
    (hatlas : Atlas (num (universeAlgebra ho) z (2 ^ r)) (n - r) =
      Atlas (num (universeAlgebra ho') z' (2 ^ r)) (n - r)) :
    BandAtlas z n m = BandAtlas z' n m

theorem scaledBandAtlas_eq_of_le_five (z : Self ho) (z' : Self ho') {n m r : ℕ}
    (hrm : r ≤ m) (hmn : m < n) (hk : n - r ≤ 5)
    (hdiv : ∀ a, 0 < a → a ≤ 2 ^ n → value (2 ^ n) a (2 ^ m) < 2 ^ n → 2 ^ r ∣ a)
    (hiter : ∀ j, 1 ≤ j → j < 2 ^ (n - r) →
      value (2 ^ (n + 1)) (j * 2 ^ r) (2 ^ r) = (j + 1) * 2 ^ r) :
    BandAtlas z n m = BandAtlas z' n m

theorem live_sub_three_div_sixteen {n a : ℕ} (hn : 7 ≤ n)
    (ha : 0 < a) (haN : a ≤ 2 ^ n) (hlive : value (2 ^ n) a (2 ^ (n - 3)) < 2 ^ n) :
    16 ∣ a

theorem thirdBandAtlas_nine_eq {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') :
    BandAtlas z 9 6 = BandAtlas z' 9 6

theorem separating_lt_gamma_six_stage_nine {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') {x : Set.Iio o}
    (hx : sig z 9 x ∉ Atlas z' 9) :
    x < gamma (universeAlgebra ho) z 6
```

## Scope Verdict

This settles the claimed narrow question completely and settles **part of** Row 12 (`RECOVER`, `Atlas z n = Atlas z' n` across unrelated strong movers): it generalizes upper-band atlas lifting from `m = r` to all `0 ≤ r ≤ m < n`, proves universal third-band divisibility by `16` for every `n ≥ 7`, and establishes unconditional stage-9 third-band invariance on `[γ_z(6), o)` (the first `n ≡ 1 (mod 4)` stage above `n = 5`, where `a < 2^(n-3)` has live numerals `{16, 32, 48}`), without settling lower bands at stage 9 or all-`n` `RECOVER` `[Lean]`.

## What Is Still Open

1. **Stage-9 lower bands (`x < γ_z(6)`) and full stage-7+ atlas equality**: `separating_lt_gamma_six_stage_nine` forces every stage-9 separating point below `γ_z(6)` `[Lean]`, leaving `[mu z, γ_z(6))` at stage 9 and full all-`n` `RECOVER` (`ROW-12-RECOVER.md`) open `[source]`.
2. **Higher stages `n ≥ 10` (`n ≡ 2 mod 4` and general `n`)**: At `(n, m, r) = (10, 7, 4)`, `live_sub_three_div_sixteen` already supplies `hdiv` `[Lean]`, and `[computation]` confirms `value 2048 (j * 16) 16 = (j + 1) * 16` for `1 ≤ j < 64`, so combining `scaledBandAtlas_eq_of_atlas_eq` with stage-6 atlas invariance (`Atlas g 6 = Atlas g' 6`) would settle `[γ_z(7), o)` at stage 10 `[hand]`. Proving `hiter` and higher-power divisibility laws analytically for an infinite family of `(n, m, r)` remains open `[conj]`.

## `#print axioms` Output (Verbatim) `[Lean]`

```text
'LogicUnity.CrossRepo.GeminiRecoverScaledBand.period_le_two_pow_mul_proj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScaledBand.divisibility_propagates_up' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScaledBand.value_upper_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScaledBand.isGeGamma_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScaledBand.gamma_shifted_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScaledBand.sig_eq_liftScaledSig' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScaledBand.scaledBandAtlas_eq_of_atlas_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScaledBand.scaledBandAtlas_eq_of_le_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScaledBand.separating_lt_gamma_of_scaledBand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScaledBand.live_at_sixteen_stage_seven' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScaledBand.live_sub_three_div_sixteen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScaledBand.iter_step_stage_nine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScaledBand.thirdBandAtlas_nine_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScaledBand.separating_lt_gamma_six_stage_nine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Proof Architecture & Double-Check

- **All-`(n, m, r)` scaled-band lifting (`isGeGamma_iff`, `gamma_shifted_eq`, `sig_eq_liftScaledSig`)** `[Lean]`: For any `0 ≤ r ≤ m < n`, `hiter` aligns `num (num z (2^r)) j` with `num z (j * 2^r)` up to `γ_z(n)` and forces `γ_g(t) = γ_z(t + r)` for all `t ≤ n - r` (in particular `γ_g(m - r) = γ_z(m)` and `γ_g(n - r) = γ_z(n)`). For any `d < k`, `isGeGamma k d` detects `γ_g(d) ≤ x` purely syntactically in `Signature k`, and `hdiv` kills all non-multiples of `2^r` on `[γ_z(m), o)`, reducing `BandAtlas z n m` to `Atlas (num z (2^r)) (n - r)`.
- **All-`n ≥ 7` divisibility propagation (`period_le_two_pow_mul_proj`, `divisibility_propagates_up`, `live_sub_three_div_sixteen`)** `[Lean]`: Iterating `AppDyadicCritical.period_next` (Dougherty–Jech 1997, Prop. 3.2(d) `[source]`) bounds `p_n(a) ≤ 2^(n-m) * p_m(a mod⁺ 2^m)`. Pure-kernel verification of `A_7` (`live_at_sixteen_stage_seven`) then propagates `16 ∣ a` to every numeral live at `2^(n-3)` in `A_n` for all `n ≥ 7`.
- **Chained pure-kernel `A_7`–`A_10` verification (`checkTableHalfFn_spec`, `iter_step_stage_nine`)** `[Lean]`: Using `value_half_row` and `value_upper_half` to halve each table recursively, `A_7` (`1..127`), `A_8` (`1..127`), `A_9` (`1..255`), and `A_10` (`16..511`) are verified in balanced binary trees by kernel `decide` (cross-checked independently in Python `[computation]`), discharging `hiter` at `(n, m, r) = (9, 6, 4)` and yielding `thirdBandAtlas_nine_eq` via `GeminiRecoverAtlasBridge.atlas_eq_through_five` `[source]`.
