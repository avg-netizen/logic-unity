# Row 12 (`RECOVER`): Even-`n` Third-Band Classification, All-`n` `ShiftMatches4` Reduction, and Unconditional Stage-8 `[γ 5, o)` Invariance

## Exact Lean Statements (All Hypotheses)

Module: `LogicUnity.CrossRepo.GeminiRecoverThirdBandEven` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverThirdBandEven.lean`).
Ambient context: `{o : Ordinal.{u}} {ho : IsSuccPrelimit o}`, `{o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}`, `ThirdBandAtlas z n := { s : Signature n | ∃ x : Set.Iio o, gamma (universeAlgebra ho) z (n - 3) ≤ x ∧ sig z n x = s }`, `ShiftMatches4 n := ∀ k, 1 ≤ k → k ≤ 16 → iterApp (value (2 ^ (n + 1))) (2 ^ (n - 4)) k = k * 2 ^ (n - 4)`, `NoLowLiveEven n := ∀ a, 0 < a → a < 2 ^ (n - 4) → value (2 ^ n) a (2 ^ (n - 3)) = 2 ^ n`.

```lean
theorem live_at_sub_three_even_subset {n a : ℕ} (hn : 4 ≤ n) (heven : Even n)
    (ha : 2 ^ (n - 4) ≤ a) (haN : a ≤ 2 ^ n)
    (hlive : value (2 ^ n) a (2 ^ (n - 3)) < 2 ^ n) :
    ∃ k, 1 ≤ k ∧ k ≤ 16 ∧ a = k * 2 ^ (n - 4) ∧
      (k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨
       k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 12 ∨ k = 16)

theorem thirdBandAtlas_eq_of_shiftMatches4 (z : Self ho) (z' : Self ho') {n : ℕ} (hn : 4 ≤ n)
    (hS : ShiftMatches4 n)
    (hmult : ∀ a, 0 < a → a ≤ 2 ^ n → value (2 ^ n) a (2 ^ (n - 3)) < 2 ^ n →
      ∃ k, 1 ≤ k ∧ k ≤ 16 ∧ a = k * 2 ^ (n - 4)) :
    ThirdBandAtlas z n = ThirdBandAtlas z' n

theorem thirdBandAtlas_eq_even_of_shiftMatches4_and_no_low (z : Self ho) (z' : Self ho')
    {n : ℕ} (hn : 4 ≤ n) (heven : Even n) (hS : ShiftMatches4 n) (hlow : NoLowLiveEven n) :
    ThirdBandAtlas z n = ThirdBandAtlas z' n

theorem separating_lt_gamma_sub_three_even (z : Self ho) (z' : Self ho')
    {n : ℕ} (hn : 4 ≤ n) (heven : Even n) (hS : ShiftMatches4 n) (hlow : NoLowLiveEven n)
    {x : Set.Iio o} (hx : sig z n x ∉ Atlas z' n) :
    x < gamma (universeAlgebra ho) z (n - 3)

theorem no_low_live_eight : NoLowLiveEven 8
theorem shiftMatches4_eight : ShiftMatches4 8

theorem thirdBandAtlas_eight_eq (z : Self ho) (z' : Self ho') :
    ThirdBandAtlas z 8 = ThirdBandAtlas z' 8

theorem separating_eight_lt_gamma_five (z : Self ho) (z' : Self ho')
    {x : Set.Iio o} (hx : sig z 8 x ∉ Atlas z' 8) :
    x < gamma (universeAlgebra ho) z 5
```

## Scope Verdict

This settles the claimed narrow question completely — proving the all-even-`n` `[2^(n-4), 2^n]` third-band live-set classification, the all-`n` `ShiftMatches4` invariance reduction, and unconditional stage-8 `[γ 5, o)` invariance — and settles only a partial (third-band, stage-8) piece of Row 12 (`RECOVER`, full atlas invariance or separation across unrelated strong movers) [Lean].

## What Is Still Open

1. **General `n ≡ 0 (mod 4)` law**: Both `NoLowLiveEven n` and `ShiftMatches4 n` hold computationally for `n = 4, 8, 12` [computation] (checked independently in Python and C) and in the Lean kernel for `n = 8` [Lean], while both fail for `n = 6, 10` (`n ≡ 2 mod 4`), where `3 * 2^(n-6)` is live at `2^(n-3)` and `iterApp (value (2^(n+1))) (2^(n-4)) 4 = 20 * 2^(n-4)` [computation]. Proving `NoLowLiveEven (4m)` and `ShiftMatches4 (4m)` for all `m ≥ 1` remains open [conj].
2. **Stage-8 lower bands (`x < γ 5`) and Row 12 globally**: `separating_eight_lt_gamma_five` forces any stage-8 separating point below `γ 5` [Lean], leaving `[0, γ 5)` at stage 8 (and full stage-6+ atlas invariance or a separating pair for `RECOVER` in `ROW-12-RECOVER.md` [source]) open.

## `#print axioms` Output (Verbatim)

Checked with `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverThirdBandEven.lean` (exit code 0, zero errors, zero warnings, no `sorry`, no `native_decide`, no import of `RoadFiniteProofOrder`):

```text
'LogicUnity.CrossRepo.GeminiRecoverThirdBandEven.live_at_sub_three_even_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverThirdBandEven.thirdBandAtlas_eq_of_shiftMatches4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverThirdBandEven.separating_lt_gamma_sub_three_of_shiftMatches4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverThirdBandEven.thirdBandAtlas_eq_even_of_shiftMatches4_and_no_low' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverThirdBandEven.separating_lt_gamma_sub_three_even' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverThirdBandEven.no_low_live_eight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverThirdBandEven.shiftMatches4_eight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverThirdBandEven.thirdBandAtlas_eight_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverThirdBandEven.separating_eight_lt_gamma_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Proof Architecture & Double-Check

- **All-even-`n` live-set classification (`live_at_sub_three_even_subset`)** [Lean]: Splits `[2^(n-4), 2^n]` into `(8u, 16u)` (via `value_upper_half_shift` to `A_{n-1}` and `live_at_sub_two_subset`), `(4u, 8u)` (via `hit_next_double` to `A_{n-1}`, `value_upper_half_shift` to `A_{n-2}`, `live_at_sub_two_subset`, and `eighth_row_parity` at even `n - 2`), and the three open intervals `(3u, 4u)`, `(2u, 3u)`, `(u, 2u)` (killed by linearity of `3u`, `2u`, `u` from `quarter_sub_two_pow_parity`, `(value_source).next`, and `value_strictMono_of_firstHit`).
- **All-`n` `ShiftMatches4` reduction (`thirdBandAtlas_eq_of_shiftMatches4`)** [Lean]: Under `ShiftMatches4 n`, `g := num z (2^(n-4))` has left-iterated numerals `num g k` agreeing with `num z (k * 2^(n-4))` up to `γ z n` (`1 ≤ k ≤ 16`). Every signature on `[γ(n-3), o)` is therefore `liftSig4 n (sig g 4 x)` filtered by the purely combinatorial predicate `isAboveGamma1`, reducing `ThirdBandAtlas z n` to `Atlas g 4`, which is mover-independent by `GeminiRecoverAtlasBridge.atlas_eq_through_five` [source].
- **Pure-kernel verification of `A_8` and `A_9` (`no_low_live_eight`, `shiftMatches4_eight`)** [Lean]: Balanced LSB-indexed binary lookup trees (`a8Tree` for `1..255` in `A_8`, `a9Tree` for `16..255` in `A_9`) are certified against the defining Laver table recursion via kernel `decide` (`checkA8All`, `checkA9All`) and strong descending induction (`a8_eq_value`, `a9_eq_value`). Both `A_8` and `A_9` values were cross-checked independently in Python and C prior to encoding [computation].
