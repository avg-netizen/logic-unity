# Row 12 (RECOVER): All-`n` Third-Band Period Classification and `[γ(n-3), o)` Atlas Invariance (plus Unconditional Stage-7)

**Status: DONE** — `/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverThirdBand.lean` (`LogicUnity.CrossRepo.GeminiRecoverThirdBand`) compiles cleanly via `/srv/vault/projects/gemini-mcp/bin/lean -j2` (exit code 0, zero warnings, zero `sorry`, zero `native_decide`).

## Exact Lean Statements (with ALL Hypotheses)

In `LogicUnity.CrossRepo.GeminiRecoverThirdBand` (with `universe u v`, `{o : Ordinal.{u}}`, `{ho : Order.IsSuccPrelimit o}`, `{o' : Ordinal.{v}}`, `{ho' : Order.IsSuccPrelimit o'}`):

```lean
theorem live_at_sub_three_ge_eighth {n a : ℕ} (hn : 5 ≤ n)
    (hp : FirstHit (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 1)))
    (ha_lo : 2 ^ (n - 3) ≤ a) (ha_hi : a ≤ 2 ^ n)
    (hlive : value (2 ^ n) a (2 ^ (n - 3)) < 2 ^ n) :
    a = 2 ^ (n - 3) ∨ a = 2 * 2 ^ (n - 3) ∨ a = 3 * 2 ^ (n - 3) ∨
    a = 4 * 2 ^ (n - 3) ∨ a = 5 * 2 ^ (n - 3) ∨ a = 6 * 2 ^ (n - 3) ∨
    a = 8 * 2 ^ (n - 3)

theorem thirdBandAtlas_eq (z : Self ho) (z' : Self ho') {n : ℕ} (hn : 5 ≤ n)
    (hp : FirstHit (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 1)))
    (hself_next : value (2 ^ (n + 1)) (2 ^ (n - 3)) (2 ^ (n - 3)) = 2 ^ (n - 2))
    (hlow : ∀ a, 0 < a → a < 2 ^ (n - 3) → value (2 ^ n) a (2 ^ (n - 3)) = 2 ^ n) :
    ThirdBandAtlas z n = ThirdBandAtlas z' n

theorem separating_lt_gamma_sub_three (z : Self ho) (z' : Self ho') {n : ℕ} (hn : 5 ≤ n)
    (hp : FirstHit (2 ^ n) (2 ^ (n - 3)) (2 ^ (n - 1)))
    (hself_next : value (2 ^ (n + 1)) (2 ^ (n - 3)) (2 ^ (n - 3)) = 2 ^ (n - 2))
    (hlow : ∀ a, 0 < a → a < 2 ^ (n - 3) → value (2 ^ n) a (2 ^ (n - 3)) = 2 ^ n)
    {x : Set.Iio o} (hx : sig z n x ∉ Atlas z' n) :
    x < gamma (universeAlgebra ho) z (n - 3)

theorem thirdBandAtlas_seven_eq {o : Ordinal.{u}} {ho : Order.IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : Order.IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') :
    ThirdBandAtlas z 7 = ThirdBandAtlas z' 7

theorem separating_lt_gamma_four_stage_seven {o : Ordinal.{u}} {ho : Order.IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : Order.IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') {x : Set.Iio o}
    (hx : sig z 7 x ∉ Atlas z' 7) :
    x < gamma (universeAlgebra ho) z 4
```

## Scope Verdict

This **settles the claimed narrow question completely** (both the all-`n` third-band classification/invariance law and its unconditional stage-7 instantiation) and **settles part of Row 12 (`RECOVER`)**: it eliminates the entire upper three bands `[γ(n-3), o)` from separating `Atlas z n` from `Atlas z' n` whenever the three finite-table conditions hold, and unconditionally forces every stage-7 separating point below `γ(4)` [Lean].

## What Is Still Open

1. **Lower bands at stage 7 (`x < γ(4)`)**: Whether `Atlas z 7 = Atlas z' 7` holds on `[0, γ(4))` (and in particular on `[γ(3), γ(4))`, where `a < 16` can be live), or whether some `x < γ(4)` separates two strong movers at stage `n = 7` [source: `ROW-12-RECOVER.md`].
2. **Higher stages `n ≥ 8`**: Discharging `hp`, `hself_next`, and `hlow` analytically (or for specific `n`, e.g. `n = 11` where computation shows all three hold) and handling stages where `hlow` fails (e.g. `n = 5, 9` where `a < 2^(n-3)` has live rows) or where `p_n(2^(n-3)) = 2^(n-2)` (even `n ≥ 6`) [computation].
3. **Full Row 12 (`RECOVER`)**: Deciding whether `Atlas z n = Atlas z' n` for all `n` (or finding a finite-stage separating pair `(z, z', n, x)`) remains open [source: `OPEN-TARGETS.md`].

## Axiom Audit (`#print axioms` verbatim)

```
'LogicUnity.CrossRepo.GeminiRecoverThirdBand.firstHit_upper_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverThirdBand.live_at_sub_three_ge_eighth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverThirdBand.iterApp_sub_three_all' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverThirdBand.thirdBandAtlas_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverThirdBand.separating_lt_gamma_sub_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverThirdBand.thirdBandAtlas_seven_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverThirdBand.separating_lt_gamma_four_stage_seven' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Method Summary

1. **All-`n` Third-Band Period Classification (`live_at_sub_three_ge_eighth`, `firstHit_upper_half`)** [Lean]: From `FirstHit (2^n) q (4*q)` (`q = 2^(n-3)`), the explicit formula for row `q` yields `q *_n (m*q + r) = (2m+1)*q + r`, which via left-distributivity forces all odd-block entries `(2m+1)*q + r` (`0 < r < q`) to die at `q`. On the upper half `a > 4*q`, `firstHit_upper_half` computes `p_n(a)` directly from `A_{n-1}` via projection. The single remaining non-multiple interval `a = 2*q + r` (`0 < r < q`) is ruled out by a self-contained LD contradiction on `u = r *_n q`: `p_n(a) = 2*q` and `A_{n-1}` projection force `a *_n (3*q) = 4*q`, whence `(2*q) *_n u = 4*q`, whereas `q *_n u = (q+r) *_n (2*q) = 8*q` forces `4*q ∣ u` and thus `(2*q) *_n u = 8*q`.
2. **Stage-3 Signature Lifting (`iterApp_sub_three_all`, `sig_eq_liftSig3`, `thirdBandAtlas_eq`)** [Lean]: Under `hp` and `hself_next`, all 8 iterates `iterApp (value (2^(n+1))) q k = k*q` (`1 ≤ k ≤ 8`) hold, so `num g k = num z (k*q)` for `g = num z q` (with `crit g = γ_z(n-3)` and `gamma g 3 = γ_z(n)`). Combined with `hlow`, the only codes live on `[γ(n-3), o)` are `{1,2,3,4,5,6,8}*q`, so `sig z n x = liftSig3 n (sig g 3 x)`. Since `isGeCrit3` detects `γ(n-3) ≤ x` purely from `sig g 3 x` and `Atlas g 3 = Atlas g' 3` (`GeminiRecoverUnrelatedMovers.atlas_eq_of_le_four`), `ThirdBandAtlas z n = ThirdBandAtlas z' n`.
3. **Unconditional Stage-7 (`thirdBandAtlas_seven_eq`, `separating_lt_gamma_four_stage_seven`)** [Lean]: Compressed binary-tree period-prefix tables for `A_7` (`N = 128`, rows `1..127`, 1,131 entries) and `A_8` (`N = 256`, rows `16..255`, 2,545 entries) are verified by pure kernel `decide` (`a7_table_ok`, `a8_table_ok`) and proved sound (`checkTable_spec`) by descending induction on row index, discharging `hp`, `hself_next`, and `hlow` at `n = 7` with zero `native_decide`.
4. **Empirical check for `n = 4..12`** [computation]: Direct Python/C table generation (verified against the Laver recurrence) confirms `live_at_sub_three_ge_eighth` for all odd `n ∈ {5, 7, 9, 11}`, and confirms all three hypotheses (`hp`, `hself_next`, `hlow`) hold simultaneously at `n = 7` and `n = 11`.
