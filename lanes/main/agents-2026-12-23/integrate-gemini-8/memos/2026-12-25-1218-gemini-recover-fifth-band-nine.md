# RECOVER (Row 12): All-`n ≥ 9` Fifth-Band Classification Law & Unconditional Stage-9 `[γ 4, o)` Atlas and Two-Point Invariance

**Module**: `LogicUnity.CrossRepo.GeminiRecoverFifthBandNine` (`/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverFifthBandNine.lean`)  
**Status**: DONE (verified with `/srv/vault/projects/gemini-mcp/bin/lean -j2`, exit code 0, zero warnings, zero `sorry`, zero `native_decide`, never imports `RoadFiniteProofOrder`).

## Main Lean Statements (All Hypotheses Included)

```lean
theorem value_pred_two_pow_of_blockShift {m r : ℕ} (hr : 1 ≤ r) (hB : BlockShift m r) :
    ∀ b, 1 ≤ b → b ≤ 2 ^ m → value (2 ^ (m + r)) (2 ^ r - 1) b = b * 2 ^ r

theorem live_sub_five_eq_fifteen_or_dvd_sixteen :
    ∀ n, 9 ≤ n → ∀ a, 0 < a → a ≤ 2 ^ n →
      value (2 ^ n) a (2 ^ (n - 5)) < 2 ^ n → a = 15 ∨ 16 ∣ a

theorem sig9_bandFourFive_eq {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) {x : Set.Iio o}
    (hlo : gamma (universeAlgebra ho) z 4 ≤ x)
    (hhi : x < gamma (universeAlgebra ho) z 5) :
    sig z 9 x =
      if ∃ u : Set.Iio o, (universeAlgebra ho).act (num (universeAlgebra ho) z 15) u = x
      then sigOfRank 9 rk9_B4a
      else sigOfRank 9 rk9_B4b

theorem bandFourFiveAtlas_nine_eq_pair {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) :
    BandFourFiveAtlas z = {sigOfRank 9 rk9_B4a, sigOfRank 9 rk9_B4b}

theorem fifthBandAtlas_nine_eq {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') :
    BandAtlas z 9 4 = BandAtlas z' 9 4

theorem separating_lt_gamma_four_stage_nine {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') {x : Set.Iio o}
    (hx : sig z 9 x ∉ Atlas z' 9) :
    x < gamma (universeAlgebra ho) z 4

theorem eqBandSig_nine_mem_of_ge_gamma_four {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') {a₀ : Letters 9} {x : Set.Iio o}
    (hge : gamma (universeAlgebra ho) z 4 ≤ x)
    (hx_lt : x < output z 9 a₀ x)
    (hout_lt : output z 9 a₀ x < gamma (universeAlgebra ho) z 9) :
    eqBandSig z 9 a₀ x ∈ EqBandAtlas z' 9
```

## Assessment

This settles the claimed narrow sub-question in full—proving the general row-`(2^r - 1)` linear law, the all-`n ≥ 9` fifth-band classification law (`a = 15 ∨ 16 ∣ a`), the unconditional exact 2-signature classification of `[γ_z(4), γ_z(5))` at stage 9, and unconditional stage-9 `[γ_z(4), o)` atlas and two-point `EqBandAtlas` invariance across unrelated movers and limit ranks—which resolves a concrete part of Row 12 (`RECOVER`) rather than the full stage-9 or all-stage conjecture. [Lean]

## Key Structural Results

1. **General Row-`(2^r - 1)` Linear Law**: Whenever `1 ≤ r` and `BlockShift m r` holds in `A_{m+r}`, row `2^r - 1` satisfies `value (2^(m+r)) (2^r - 1) b = b * 2^r` for `1 ≤ b ≤ 2^m` (`value_pred_two_pow_of_blockShift`) [Lean]. Applied to `blockShift_five_four` and `blockShift_six_four`, this gives `value 512 15 b = b * 16` (`1 ≤ b ≤ 32`), `FirstHit 512 15 32`, `value (2^n) 15 (2^(n-4)) = 2^n` for all `n ≥ 9` (`value_fifteen_sub_four_eq`), and `value 1024 15 b = b * 16` (`1 ≤ b ≤ 64`) [Lean].
2. **All-`n ≥ 9` Fifth-Band Classification Law**: Every numeral `a` live at `2^(n-5)` in `A_n` (`n ≥ 9`) satisfies `a = 15 ∨ 16 ∣ a` (`live_sub_five_eq_fifteen_or_dvd_sixteen`), proved by induction from `A_9` using `period_le_two_pow_mul_proj` on the lower half and `value_upper_half` + `live_sub_four_div_sixteen` on the upper half [Lean]. Consequently, every `a ≠ 15` with `¬ (16 ∣ a)` hits `2^n` at `2^(n-5)` (`noLowLive_sub_five_ne_fifteen`) [Lean].
3. **Exact 2-Signature Split on `[γ_z(4), γ_z(5))` at Stage 9**: The single surviving non-multiple-of-16 mover `num z 15` satisfies `(num z 15)(num z 15) = num z 240` below `γ_z(9)` (via `value 1024 15 15 = 240`) and `crit(num z 15) = γ_z(0)` [Lean]. By the universal adjoint law (`self_app_eq_iff_mem_range` / `self_app_lt_iff_not_mem_range`), `sig z 9 x` on `[γ_z(4), γ_z(5))` equals `sigOfRank 9 rk9_B4a` (`15` tied with `240` at rank 4) iff `x ∈ ran(num z 15)` (witnessed by `x = γ_z(4) = (num z 15)(γ_z(0))`), and `sigOfRank 9 rk9_B4b` (`15` strictly above `240` at rank 5) otherwise (witnessed by `x = γ_z(4) + γ_z(0)`) [Lean]. The two signatures are distinct (`sig9_B4a_ne_sig9_B4b`) and mover/rank-independent (`bandFourFiveAtlas_nine_eq`) [Lean].
4. **Tightened Stage-9 Separating-Point Bound & Two-Point Transfer**: Combining `bandFourFiveAtlas_nine_eq` with `fourthBandAtlas_nine_eq` gives `BandAtlas z 9 4 = BandAtlas z' 9 4` (`fifthBandAtlas_nine_eq`), forces every stage-9 separating point into `x < γ_z(4)` (`separating_lt_gamma_four_stage_nine`), and transfers every stage-9 two-point `eqBandSig` at `x ≥ γ_z(4)` into `EqBandAtlas z' 9` (`eqBandSig_nine_mem_of_ge_gamma_four`) [Lean].

## What Is Still Open

- **Stage-9 lower bands `[0, γ_z(4))`** (and stages `6..8` below their respective scaled bands): at `[γ_z(3), γ_z(4))` in stage 9, additional non-multiples of 16 become live at `8 = 2^(9-6)` (first threshold where `15` and other odd rows interact below `γ_z(9)`), so proving or refuting `Atlas z 9 = Atlas z' 9` on `[0, γ_z(4))` remains open [hand].
- **All-stage `RECOVER` (`Atlas z n = Atlas z' n` for `n ≥ 6`) and two-point `EqBandAtlas` equality for `n ≥ 6`**: full stage-6..9 and all-`n` recovery across unrelated movers and ranks remains open [source].
- **Higher-`n` scaling-band transfer**: `live_sub_five_eq_fifteen_or_dvd_sixteen` already holds for all `n ≥ 9` [Lean], so once `BlockShift (n - 3) 4` and stage-`(n - 4)` atlas invariance are known for `n ≥ 10`, the same `[γ_z(4), γ_z(5))` mechanism should lift to `n ≥ 10` [conj].

## Verbatim `#print axioms` Output

```
'LogicUnity.CrossRepo.GeminiRecoverFifthBandNine.value_pred_two_pow_of_blockShift' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverFifthBandNine.value_fifteen_stage_nine' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverFifthBandNine.value_fifteen_stage_ten' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverFifthBandNine.firstHit_fifteen_stage_nine' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverFifthBandNine.value_fifteen_sub_four_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverFifthBandNine.live_at_sixteen_stage_nine' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverFifthBandNine.live_sub_five_eq_fifteen_or_dvd_sixteen' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverFifthBandNine.noLowLive_sub_five_ne_fifteen' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverFifthBandNine.sig9_B4a_ne_sig9_B4b' depends on axioms: [propext]
'LogicUnity.CrossRepo.GeminiRecoverFifthBandNine.sig_five_of_Ico' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverFifthBandNine.sig9_bandFourFive_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverFifthBandNine.sig9_gamma_four_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverFifthBandNine.exists_mem_bandFourFive_B4b' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverFifthBandNine.bandFourFiveAtlas_nine_eq_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverFifthBandNine.bandFourFiveAtlas_nine_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverFifthBandNine.fifthBandAtlas_nine_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverFifthBandNine.separating_lt_gamma_four_stage_nine' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverFifthBandNine.eqBandSig_nine_mem_of_ge_gamma_four' depends on axioms: [propext, Classical.choice, Quot.sound]
```
