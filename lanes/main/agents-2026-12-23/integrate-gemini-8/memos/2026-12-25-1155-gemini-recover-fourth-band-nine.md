# Row 12 (`RECOVER`): All-`n ≥ 8` Fourth-Band Divisibility by 16, Unconditional `ScalingEmbed 5 4` & `ScalingEmbed 6 4`, and Stage-9 `[γ 5, o)` Atlas & Two-Point Invariance

**Module**: `LogicUnity.CrossRepo.GeminiRecoverFourthBandNine` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverFourthBandNine.lean`)  
**Status**: `DONE` (`/srv/vault/projects/gemini-mcp/bin/lean -j2` exited `0`, zero errors/warnings, no `sorry`, no `native_decide`, no `RoadFiniteProofOrder`).

## Exact Lean Statements (Main Theorems) [Lean]

```lean
theorem live_sub_four_div_sixteen {n a : ℕ} (hn : 8 ≤ n)
    (ha : 0 < a) (haN : a ≤ 2 ^ n) (hlive : value (2 ^ n) a (2 ^ (n - 4)) < 2 ^ n) :
    16 ∣ a

theorem noLowLive_sub_four_lt_sixteen {n a : ℕ} (hn : 8 ≤ n) (ha : 0 < a) (ha16 : a < 16) :
    value (2 ^ n) a (2 ^ (n - 4)) = 2 ^ n

theorem scalingEmbed_five_four : ScalingEmbed 5 4
theorem scalingEmbed_six_four  : ScalingEmbed 6 4

theorem fourthBandAtlas_nine_eq {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') :
    BandAtlas z 9 5 = BandAtlas z' 9 5

theorem separating_lt_gamma_five_stage_nine {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') {x : Set.Iio o}
    (hx : sig z 9 x ∉ Atlas z' 9) :
    x < gamma (universeAlgebra ho) z 5

theorem eqBandSig_nine_mem_of_ge_gamma_five {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') {a₀ : Letters 9} {x : Set.Iio o}
    (hge : gamma (universeAlgebra ho) z 5 ≤ x)
    (hx_lt : x < output z 9 a₀ x)
    (hout_lt : output z 9 a₀ x < gamma (universeAlgebra ho) z 9) :
    eqBandSig z 9 a₀ x ∈ EqBandAtlas z' 9

theorem fourthBandAtlas_ten_eq_of_atlas_six {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho')
    (hiter11 : ∀ j, 1 ≤ j → j < 64 → value 2048 (j * 16) 16 = (j + 1) * 16)
    (hatlas6 : Atlas (num (universeAlgebra ho) z 16) 6 =
      Atlas (num (universeAlgebra ho') z' 16) 6) :
    BandAtlas z 10 6 = BandAtlas z' 10 6
```

## Scope Verdict

This settles **part** of Row 12 (`RECOVER`): it proves the all-`n ≥ 8` fourth-band divisibility law `value (2^n) a (2^(n-4)) < 2^n → 16 ∣ a` [Lean], unconditional full scaling embeddings `2^4 · A_5 ↪ A_9` and `2^4 · A_6 ↪ A_10` [Lean], unconditional stage-9 `[γ_z(5), o)` atlas and two-point `EqBandAtlas` invariance (tightening the prior stage-9 bound from `γ_z(6)` to `γ_z(5)`) [Lean], and the conditional stage-10 `[γ_z(6), o)` reduction [Lean]; it does **not** settle full `RECOVER` or lower bands below `γ_z(5)` at stage 9.

## What Is Still Open

- **Stage 9 below `γ_z(5)`**: bands `[0, γ_z(5))` at stage 9 remain open (`BandAtlas z 9 5 = BandAtlas z' 9 5` closes `[γ_z(5), o)` only) [hand].
- **Stage 10 `[γ_z(6), o)` unconditional closure**: requires integrating stage-6 full atlas invariance (`GeminiRecoverAtlasSix.lean`, currently in inbox) into the repo and verifying `hiter11` (`value 2048 (j * 16) 16 = (j + 1) * 16` for `1 ≤ j < 64`, checked in Python) [computation].
- **All-`n` `RECOVER` (single-point and two-point)**: full stage-`n` invariance for all `n ≥ 7` (and `EqBandAtlas z n = EqBandAtlas z' n` for all `n ≥ 6`) remains open [source: `ROW-12-RECOVER.md`].

## Method & Key Results

1. **All-`n ≥ 8` Fourth-Band Divisibility** [Lean]: Pure-kernel verification of `A_7`–`A_8` (`BTree` + `tblLookupHalfFn` exploiting `value_upper_half`) proves `live_at_sixteen_stage_eight` (15 live rows in `A_8`, all multiples of 16) [Lean][computation]. Propagating upward via `divisibility_propagates_up` yields `live_sub_four_div_sixteen` and `noLowLive_sub_four_lt_sixteen` for all `n ≥ 8` [Lean].
2. **Scaling Embeddings `ScalingEmbed 5 4` & `ScalingEmbed 6 4`** [Lean]: `scalingEmbed_iff_blockShift` (via `dyadic_left_distrib`) and `scalingEmbed_succ_of_lower_half` (via `value_upper_half` + `value_half_row`) lift pure-kernel verification of `BlockShift 5 4` in `A_9` and the lower half (`1 ≤ j < 32`) of `BlockShift 6 4` in `A_10` to full `32 × 32` and `64 × 64` embeddings `2^4 · A_5 ↪ A_9` and `2^4 · A_6 ↪ A_10` [Lean].
3. **Stage-9 `[γ 5, o)` Atlas & Two-Point Transfer** [Lean]: Instantiating `scaledBandAtlas_eq_of_le_five` and the new pointwise two-point lift `eqBandSig_mem_of_sig_mem` / `eqBandSig_mem_of_scaledBand` at `(n, m, r) = (9, 5, 4)` gives `fourthBandAtlas_nine_eq`, `separating_lt_gamma_five_stage_nine`, and `eqBandSig_nine_mem_of_ge_gamma_five` unconditionally [Lean].

## Verbatim `#print axioms` Output [Lean]

```text
'LogicUnity.CrossRepo.GeminiRecoverFourthBandNine.live_at_sixteen_stage_eight' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverFourthBandNine.live_sub_four_div_sixteen' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverFourthBandNine.noLowLive_sub_four_lt_sixteen' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverFourthBandNine.scalingEmbed_iff_blockShift' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverFourthBandNine.blockShift_upper_half_of_blockShift' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverFourthBandNine.scalingEmbed_succ_of_lower_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverFourthBandNine.blockShift_five_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverFourthBandNine.scalingEmbed_five_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverFourthBandNine.blockShift_six_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverFourthBandNine.scalingEmbed_six_four' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverFourthBandNine.num_mul_agree_of_scalingEmbed' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverFourthBandNine.eqBandSig_mem_of_sig_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverFourthBandNine.eqBandSig_mem_of_scaledBand' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverFourthBandNine.fourthBandAtlas_nine_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverFourthBandNine.separating_lt_gamma_five_stage_nine' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverFourthBandNine.eqBandSig_nine_mem_of_ge_gamma_five' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverFourthBandNine.fourthBandAtlas_ten_eq_of_atlas_six' depends on axioms: [propext, Classical.choice, Quot.sound]
```
