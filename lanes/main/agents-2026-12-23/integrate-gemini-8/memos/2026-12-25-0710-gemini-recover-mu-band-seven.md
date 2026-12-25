# Row 12 (`RECOVER`): Unconditional Stage-7 `[mu z, γ 2)` Atlas Rigidity and General `mu`-Shift Laws

**Status:** DONE  
**Module:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverMuBandSeven.lean` (`LogicUnity.CrossRepo.GeminiRecoverMuBandSeven`)  
**Check:** `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverMuBandSeven.lean` — exit code 0, zero warnings, zero `sorry`, zero `native_decide`, does not import `RoadFiniteProofOrder`.

## Exact Lean Statements of the Main Theorems [Lean]

```lean
theorem act_mu_eq_mu_app {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (g h : Self ho) :
    (universeAlgebra ho).act g (mu h) = mu ((universeAlgebra ho).app g h)

theorem act_num_mu_eq_mu_succ {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) {a : ℕ} (ha : 0 < a) :
    (universeAlgebra ho).act (num (universeAlgebra ho) z a) (mu z) =
      mu (num (universeAlgebra ho) z (a + 1))

theorem value_quarter_row {k r : ℕ} (hr : 0 < r) (hr_le : r ≤ 2 ^ k) :
    value (2 ^ (k + 2)) (2 ^ k) r = 2 ^ k + r

theorem act_num_two_pow_add_ge {α : Type*} [LinearOrder α] [WellFoundedLT α]
    (E : EmbeddingAlgebra α) (j : E.A)
    {k r m : ℕ} (hr : 0 < r) (hr_le : r ≤ 2 ^ k) (hm : m ≤ k + 2)
    {x : α} (hx : x < gamma E j k) (hge : gamma E j m ≤ E.act (num E j r) x) :
    gamma E j m ≤ E.act (num E j (2 ^ k + r)) x

theorem mu_twelve_gt_gamma_seven {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) :
    gamma (universeAlgebra ho) z 7 < (universeAlgebra ho).act (num (universeAlgebra ho) z 11) (mu z)

theorem mu_thirtytwo_gt_gamma_seven {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) :
    gamma (universeAlgebra ho) z 7 < (universeAlgebra ho).act (num (universeAlgebra ho) z 31) (mu z)

theorem sig7_R4 {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    (z : Self ho) {x : Set.Iio o}
    (hlo : mu z ≤ x) (hhi : x < gamma (universeAlgebra ho) z 2) :
    sig z 7 x = sigOfRank 7 rk7_R4

theorem r4BandAtlas_seven_eq
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') :
    R4BandAtlas z 7 = R4BandAtlas z' 7

theorem separating_not_mem_r4_seven
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') {x : Set.Iio o}
    (hsep : sig z 7 x ∉ Atlas z' 7) :
    ¬ (mu z ≤ x ∧ x < gamma (universeAlgebra ho) z 2)
```

## Verdict

This settles the claimed narrow question completely (`R4BandAtlas z 7 = {sigOfRank 7 rk7_R4}` unconditionally for all limit ordinals `o` and strong movers `z`), settling one band (`[mu z, γ 2)`) of stage 7 of Row 12 (`RECOVER`) while leaving the middle band `[γ 2, γ 4)` at stage 7 and all stages `n ≥ 8` open. [Lean]

## What Is Still Open

1. **Stage-7 middle band `[γ 2, γ 4)`**: Combined with `[0, mu z)` (`2026-12-25-0648-gemini-recover-lower-band.md`) [source] and `[γ 4, o)` (`2026-12-25-0634-gemini-recover-upper-band.md`) [source], any stage-7 separating point `x` between unrelated strong movers is now forced into `[γ 2, γ 4)`. Classifying `[γ 2, γ 4)` at stage `n = 7` (where `4`, `8`, `12`, `16`, and `32`-period terms interact with `mu (num 4)`) remains open. [hand]
2. **All-`n` `RECOVER` (`Atlas z n = Atlas z' n` for every `n`)**: The general laws `act_mu_eq_mu_app`, `act_num_mu_eq_mu_succ`, `value_quarter_row`, and `act_num_two_pow_add_ge` hold for all `n` without `Leveled` or finite-table hypotheses [Lean], but extending full-atlas equality to `n ≥ 8` or constructing a separating mover pair at some `n ≥ 7` remains open. [source]

## Verbatim `#print axioms` Output [Lean]

```
'LogicUnity.CrossRepo.GeminiRecoverMuBandSeven.act_mu_eq_mu_app' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverMuBandSeven.act_num_mu_eq_mu_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverMuBandSeven.value_quarter_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverMuBandSeven.act_num_two_pow_add_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverMuBandSeven.mu_twelve_gt_gamma_seven' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverMuBandSeven.mu_thirtytwo_gt_gamma_seven' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverMuBandSeven.sig7_R4' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverMuBandSeven.r4BandAtlas_seven_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverMuBandSeven.separating_not_mem_r4_seven' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Proof Architecture [Lean]

- **Universal `mu`-shift law (`MuShiftLaws`)**: First-order elementarity (`Form.allObj`/`Form.exObj`) shows every strong mover `g` preserves strict suprema (`act_sup_of_strict_sup`), giving `g(mu h) = mu (app g h)` and `(num a)(mu z) = mu (num (a + 1))`. Consequently, any `y < (num (a + 1))(crit (num (a + 1)))` satisfies `(num (a + 1))(y) < (num a)(mu z)` (`act_num_mu_gt_of_lt_crit_image`). [Lean]
- **All-`n` quarter-row law (`QuarterRowAndResidue`)**: Using Dougherty–Jech Prop. 3.2(d) (`period_next`, `AppDyadicCritical.lean`) [source] and `(value_source _).period_mod`, `value (2^(k + 2)) (2^k) r = 2^k + r` for all `1 ≤ r ≤ 2^k`, propagating `γ m ≤ (num r)(x)` to `γ m ≤ (num (2^k + r))(x)` whenever `x < γ k` and `m ≤ k + 2`. [Lean]
- **Verified `A_7` table & 70 dead numerals (`VerifiedA7`, `Stage7MuLowerBounds`)**: The full `128 × 128` 7th Laver table `A_7` is verified against `value 128` via `by decide` (`a7_eq_value`, no `native_decide`). Applying `gamma_three_lt_app_mu` (`GeminiRecoverUnrelatedMovers2`) [source] to the shifted movers `num 2` and `num 16` yields `γ 7 < 11(mu z)` (`mu_twelve_gt_gamma_seven`) and `γ 7 < 31(mu z)` (`mu_thirtytwo_gt_gamma_seven`), which together with five direct `act_num_mu_gt_of_lt_crit_image` base cases (`5, 6, 13, 14, 47`), three corollaries of `m = 11` (`7, 9, 10`), row-16 lifting (`17..32`), and quarter-row lifting (`k = 5, 6`) place all 70 dead numerals at or above `γ 7` on `[mu z, γ 2)`. [Lean]
- **Exact stage-7 signature (`Stage7R4BandAtlas`)**: The remaining 58 numerals collapse to 5 strictly ordered values `< γ 7`: `x` (`4 ∣ m`, 32 numerals), `3(x) < 2(x) < 1(x)` (`m % 16 ∈ {3, 2, 1}`, 24 numerals, ordered via `act_app_lt_act_iff` and `self_app_lt_iff_not_mem_range`), and `15(x) = 79(x)` (`m ∈ {15, 79}`, 2 numerals, collapsed via `act_num_two_pow_add_eq` at `k = 6`). [Lean]
