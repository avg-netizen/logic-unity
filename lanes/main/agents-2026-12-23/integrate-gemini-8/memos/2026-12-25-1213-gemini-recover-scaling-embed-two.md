# Row 12 (`RECOVER`): Exact `r = 2` Scaling-Embedding Characterization, Refutation of `ShiftMatches4 6`, and All-`n` Sixteenth-Row Period Laws

**Status: DONE** — `/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverScalingEmbedTwo.lean` (`LogicUnity.CrossRepo.GeminiRecoverScalingEmbedTwo`) compiles cleanly with `/srv/vault/projects/gemini-mcp/bin/lean -j2` (`exit 0`, zero errors/warnings, zero `sorry`, zero `native_decide`, never imports `RoadFiniteProofOrder`).

## Main Lean Statements (with all hypotheses)

```lean
-- Exact r = 2 and odd-r characterizations, all-n >= 7 obstruction, and ShiftMatches4 6 refutation [Lean]
theorem positiveResidue_128_value_12_4 {n : ℕ} (hn : 7 ≤ n) :
    PositiveResidue 128 (value (2 ^ n) 12 4) = 80
theorem value_12_4_ne_16 {n : ℕ} (hn : 7 ≤ n) : value (2 ^ n) 12 4 ≠ 16
theorem not_scalingEmbed_five_two : ¬ ScalingEmbed 5 2
theorem not_scalingEmbed_of_ge_five_two {m : ℕ} (hm : 5 ≤ m) : ¬ ScalingEmbed m 2
theorem scalingEmbed_two_iff_le_four {m : ℕ} (hm : 1 ≤ m) : ScalingEmbed m 2 ↔ m ≤ 4
theorem scalingEmbed_odd_iff_le_two {m r : ℕ} (hm : 1 ≤ m) (hr : Odd r) : ScalingEmbed m r ↔ m ≤ 2
theorem not_shiftMatches4_six :
    ¬ (∀ k, 1 ≤ k → k ≤ 16 → iterApp (value (2 ^ 7)) 4 k = k * 4)

-- All-n sixteenth-row period laws for 2^(n-4) in A_n [Lean]
theorem firstHit_sub_four_of_even {n : ℕ} (hn : 4 ≤ n) (he : Even n) :
    FirstHit (2 ^ n) (2 ^ (n - 4)) (2 ^ (n - 2))
theorem firstHit_sub_four_odd_dichotomy {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) :
    FirstHit (2 ^ n) (2 ^ (n - 4)) (2 ^ (n - 3)) ∨
    FirstHit (2 ^ n) (2 ^ (n - 4)) (2 ^ (n - 2))
theorem value_sub_four_odd_cases {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) :
    value (2 ^ n) (2 ^ (n - 4)) (2 ^ (n - 4)) = 6 * 2 ^ (n - 4) ∨
    value (2 ^ n) (2 ^ (n - 4)) (2 ^ (n - 4)) = 14 * 2 ^ (n - 4)
theorem firstHit_sub_four_odd_iff_diag {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) :
    FirstHit (2 ^ n) (2 ^ (n - 4)) (2 ^ (n - 2)) ↔
      value (2 ^ n) (2 ^ (n - 4)) (2 ^ (n - 4)) = 6 * 2 ^ (n - 4)
theorem firstHit_sub_four_odd_short_iff_diag {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) :
    FirstHit (2 ^ n) (2 ^ (n - 4)) (2 ^ (n - 3)) ↔
      value (2 ^ n) (2 ^ (n - 4)) (2 ^ (n - 4)) = 14 * 2 ^ (n - 4)
```

Also verified in `A_7` via pure-kernel `decide` on the 128-row binary-tree table (`a7_spec`): `value_128_12_4 : value (2 ^ 7) 12 4 = 80`, `value_128_8_8 : value (2 ^ 7) 8 8 = 112`, `firstHit_128_8_16 : FirstHit (2 ^ 7) 8 16`, `firstHit_128_12_16 : FirstHit (2 ^ 7) 12 16`, `firstHit_128_4_16 : FirstHit (2 ^ 7) 4 16` `[Lean]`.

## Assessment

This completely settles the claimed narrow question (`ScalingEmbed m 2 ↔ m ≤ 4`, `ScalingEmbed m r ↔ m ≤ 2` for odd `r`, `¬ ShiftMatches4 6`, and the all-`n` sixteenth-row period laws for `2^(n-4)` in `A_n`), thereby refuting the naive even-shift conjecture `Even r → ScalingEmbed m r` for every `m ≥ 5` and settling part of Open Question #2 of `2026-12-25-1127-gemini-recover-scaling-embed-even.md` and part of Row 12 (`RECOVER`).

## Proof Mechanism & Computational Cross-Check

- **Refutation at `r = 2` (`[Lean]`)**: Kernel-verified `value (2^7) 12 4 = 80` projects via `value_proj_le` to `PositiveResidue 128 (value (2^n) 12 4) = 80 ≠ 16` for all `n ≥ 7`. By `scalingEmbed_iff_blockShift` and left-monotonicity (`scalingEmbed_mono_left`), `¬ ScalingEmbed m 2` for all `m ≥ 5`; combined with `scalingEmbed_one..four` (from `GeminiRecoverAtlasBridge` `[source]`) this yields `ScalingEmbed m 2 ↔ m ≤ 4`. Combined with `shiftMatches4_iff_scalingEmbed_five_of_even` at `n = 6`, it proves `¬ ShiftMatches4 6`.
- **All-`n` sixteenth-row laws (`[Lean]`)**: For even `n ≥ 6`, `a = 2^(n-4)` is the Type B eighth row in `A_{n-1}` (period `4a`, `a * a = 2a`, `a * 2a = 4a`). If `p_n(a) = 8a`, strict monotonicity below the half-period forces `a *_n a = 2a` and `a *_n 2a = 4a`, whence left distributivity gives `(2a) *_n (2a) = 4a`, contradicting Type A (`12a`) for `2^(n-3)` in `A_n`. For odd `n ≥ 5`, `a` is Type A in `A_{n-1}` (`p_{n-1}(a) = 2a`, `a * a = 6a`), forcing `p_n(a) ∈ {2a, 4a}` and `a *_n a ∈ {6a, 14a}`; under `p_n(a) = 2a` and `a *_n a = 6a`, left distributivity gives `(6a) *_n (6a) = a *_n (6a) = 2^n`, contradicting `FirstHit (2^n) (6a) (4a)` (`firstHit_half_sub_two_pow`) since `4a ∤ 6a`.
- **C cross-check on `A_4..A_{13}` (`[computation]`)**: Independently verified `value (2^n) 12 4 = 2^n - 48 ≡ 80 (mod 128)` for `n = 7..12`, `BlockShift 5 6` fails in `A_{11}` at `a = 3` (`T[192][64] = 1280 ≠ 256`), `BlockShift m 4` holds for `m = 4..8` (`A_8..A_{12}`), and row `2^(n-4)` has period `2^(n-2)` for `n ≡ 0, 1, 2 (mod 4)` and `2^(n-3)` for `n ≡ 3 (mod 4)`.

## What Is Still Open

1. **Higher-shift `ScalingEmbed m r` threshold (`[conj]`)**: Whether `ScalingEmbed 5 r ↔ 4 ∣ r` (or more generally whether `ScalingEmbed m r` requires `2^{f(m)} ∣ r` with `f(m) = 2` for `m = 5`, matching the failure of `BlockShift 5 6` in `A_{11}` and success of `BlockShift m 4` for `m ≤ 8`).
2. **Odd-`n` mod-4 periodicity of `2^(n-4)` (`[conj]`)**: Proving for all odd `n ≥ 5` that `value (2^n) (2^(n-4)) (2^(n-4)) = 6 * 2^(n-4)` when `n ≡ 1 (mod 4)` and `14 * 2^(n-4)` when `n ≡ 3 (mod 4)` (which by `firstHit_sub_four_odd_iff_diag` would complete the exact all-`n` sixteenth-row period formula).
3. **Row 12 (`RECOVER`)**: Full stage-by-stage recovery of `A_n` from stage 7 onward (Laver's 1995 Theorem 2.6 / `ROW-12-RECOVER.md` `[source]`).

## `#print axioms` Output (verbatim)

```text
'LogicUnity.CrossRepo.GeminiRecoverScalingEmbedTwo.value_128_12_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScalingEmbedTwo.value_128_8_8' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScalingEmbedTwo.firstHit_128_8_16' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScalingEmbedTwo.firstHit_128_12_16' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScalingEmbedTwo.firstHit_128_4_16' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScalingEmbedTwo.positiveResidue_128_value_12_4' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScalingEmbedTwo.value_12_4_ne_16' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScalingEmbedTwo.not_scalingEmbed_five_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScalingEmbedTwo.not_scalingEmbed_of_ge_five_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScalingEmbedTwo.scalingEmbed_two_iff_le_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScalingEmbedTwo.scalingEmbed_odd_iff_le_two' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScalingEmbedTwo.not_shiftMatches4_six' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScalingEmbedTwo.firstHit_sub_four_of_even' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScalingEmbedTwo.firstHit_sub_four_odd_dichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScalingEmbedTwo.value_sub_four_odd_cases' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScalingEmbedTwo.firstHit_sub_four_odd_iff_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverScalingEmbedTwo.firstHit_sub_four_odd_short_iff_diag' depends on axioms: [propext, Classical.choice, Quot.sound]
```
