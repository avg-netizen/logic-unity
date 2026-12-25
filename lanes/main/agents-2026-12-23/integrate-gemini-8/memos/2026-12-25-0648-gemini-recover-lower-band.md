# Memo: Row 12 (`RECOVER`) — Unconditional All-`n` Lower-Band Atlas Classification on `[0, mu z)`

**Status**: DONE — `/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverLowerBand.lean` (`LogicUnity.CrossRepo.GeminiRecoverLowerBand`) compiles with exit code 0, zero warnings, zero `sorry`, and zero `native_decide` under `/srv/vault/projects/gemini-mcp/bin/lean -j2`.

## Main Lean Statements (All Hypotheses Included)

```lean
-- LogicUnity.CrossRepo.GeminiRecoverLowerBand
theorem lowerBandAtlas_eq_canonical
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) {n : ℕ} (hn : 2 ≤ n) :
    LowerBandAtlas z n = (canonicalLowerAtlas n : Set (Signature n))

theorem lowerBandAtlas_eq
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') {n : ℕ} (hn : 2 ≤ n) :
    LowerBandAtlas z n = LowerBandAtlas z' n

theorem separating_ge_mu
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') {n : ℕ} (hn : 2 ≤ n) {x : Set.Iio o}
    (hsep : sig z n x ∉ Atlas z' n) :
    mu z ≤ x

theorem canonicalLowerAtlas_card {n : ℕ} (hn : 3 ≤ n) :
    (canonicalLowerAtlas n).card = 4

theorem canonicalLowerAtlas_card_two :
    (canonicalLowerAtlas 2).card = 3

theorem initialBandAtlas_eq
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') {n : ℕ} (hn : 1 ≤ n) :
    InitialBandAtlas z n = InitialBandAtlas z' n
```
Here `LowerBandAtlas z n := {s | ∃ x : Set.Iio o, x < mu z ∧ sig z n x = s}`, `InitialBandAtlas z n := {s | ∃ x : Set.Iio o, x < gamma (universeAlgebra ho) z 1 ∧ sig z n x = s}`, and `sig`, `Atlas` are imported directly from `LogicUnity.CrossRepo.DotRecoverFullOrbitAtlas` (and `mu` from `LogicUnity.CrossRepo.GeminiRecoverUnrelatedMovers`) [Lean].

**Scope verdict**: This settles **part of** Row 12 (`RECOVER`, `Atlas z n = Atlas z' n` for all `n` and all unrelated strong movers `z, z'`): it unconditionally classifies the entire lower-band slice `[0, mu z)` for every `n ≥ 2` (and `[0, γ 1)` for every `n ≥ 1`) with no `Leveled` or finite-table assumptions, but does not settle the middle band `[mu z, γ(n - 2))` for `n ≥ 7`.

## What Is Still Open

- For Row 12 (`RECOVER`), combined with the existing all-`n` upper-band invariance on `[γ(n - 2), o)` [source: `2026-12-25-0440`, `0632`, `0634`] and full-atlas invariance through `n ≤ 6` [source: `GeminiRecoverUnrelatedMovers`, `GeminiRecoverUnrelatedMovers2`, `2026-12-25-0330`], the remaining open region for all-`n` atlas equality `Atlas z n = Atlas z' n` is the middle band `[mu z, γ(n - 2))` at stages `n ≥ 7` (where multiple active numerals interact below `γ n`) [source].

## `#print axioms` Output (Verbatim)

```text
'LogicUnity.CrossRepo.GeminiRecoverLowerBand.initialBandAtlas_eq_canonical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLowerBand.initialBandAtlas_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLowerBand.separating_ge_gamma_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLowerBand.lowerBandAtlas_eq_canonical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLowerBand.lowerBandAtlas_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLowerBand.separating_ge_mu' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLowerBand.canonicalInitialAtlas_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLowerBand.canonicalLowerAtlas_card_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverLowerBand.canonicalLowerAtlas_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Proof Architecture (General All-`n` Laws)

1. **Finite Laver Quarter-Row Law (`value_quarter_row`)** [Lean]: Using `AppDyadicCritical.period_next` (Dougherty–Jech 1997, Prop. 3.2(d) [source]) and `hit_iff_dvd`, every `1 ≤ r ≤ 2^k` satisfies `value (2^(k + 2)) (2^k) r = 2^k + r` in `A_{k+2}`. Lifting via `RealizeAbstractTables.table_mul` yields the general composition law `act_num_two_pow_add_eq` (`(num (2^k + r))(x) = (num (2^k))((num r)(x))` below `γ(k + 2)` for `x < γ k`), the dyadic critical shift `act_num_two_pow_gamma` (`(num (2^k))(γ k) = γ(k + 1)`), and exact Mersenne shifts `act_num_mersenne_gamma_zero`/`one` (`(num (2^k - 1))(γ 0) = γ k`, `(num (2^k - 1))(γ 1) = γ(k + 1)` for all `k ≥ 1`) [Lean].
2. **Binary Zero-Bit Decomposition (`firstZeroBit`, `secondZeroBit`)** [Lean]: Every `m ≥ 1` satisfies `m % 2^(f + 1) = 2^f - 1` (`f = firstZeroBit m`) and `m % 2^(s + 1) = 2^s - 1 - 2^f` (`s = secondZeroBit m > f`). Together with `act_num_mod_eq`, this collapses every numeral's action on `[γ 0, γ 1)` to `2^f - 1` (`act_num_band1`, live iff `f < n`) and on `[γ 1, mu z)` to `ms (s - 1) f := 2^s - 1 - 2^f` (`act_num_band23`, live iff `s < n`) [Lean].
3. **Unified `k`-Induction on `[γ 1, mu z)` (`mersenne_shift_spec`)** [Lean]: Inducting on `k ≥ 1` simultaneously over all `x ∈ [γ 1, mu z)` proves:
   - on `range(z) ∩ [γ 1, mu z)` (`x = z(u)` with `u ∈ [γ 0, γ 1)`), all `k + 1` numerals `ms k j` (`0 ≤ j ≤ k`) collapse to `(num (2^(k + 1) - 1))(u)`, yielding `lowerSig2 n` (witnessed by `x = γ 1`);
   - on `[γ 1, mu z) \ range(z)`, the `k + 1` outputs `(num (ms k j))(x)` lie in `[γ(k + 1), γ(k + 2))` and are strictly increasing in `j` (using `act_num_two_pow_add_eq` for `j < k` and the Galois-adjoint transfer `act_app_lt_act_of_lt_act_adj` from `GeminiRecoverUnrelatedMovers` at the top step `j = k → k + 1`), yielding `lowerSig3 n` (witnessed by `exists_gap_below_mu z`). At `n = 2`, `lowerSig2 2 = lowerSig3 2` (only `m = 4` is live), giving cardinality `3`; for all `n ≥ 3`, all `4` signatures are distinct (`canonicalLowerAtlas_card`) [Lean].
