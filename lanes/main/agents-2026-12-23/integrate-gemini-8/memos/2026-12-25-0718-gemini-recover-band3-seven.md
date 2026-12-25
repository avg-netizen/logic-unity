# Row 12 (`RECOVER`): Unconditional Stage-7 `[μ₄, γ 4)` Atlas Rigidity and Exact `[γ 3, γ 4)` Threshold Laws

## 1. Exact Lean Statements of the Main Theorems (All Hypotheses)

Module: `LogicUnity.CrossRepo.GeminiRecoverBandThreeSeven`
File: `/srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverBandThreeSeven.lean`

All theorems below are in context `{o : Ordinal.{u}} {ho : IsSuccPrelimit o}` (and `{o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}` where `z'` appears), with `Alg := alg ho` (the self-embedding algebra on `Set.Iio o`), `γ z n := RealizeAbstractTables.gamma (alg ho) z n`, `mu4 z := mu (num (alg ho) z 4)`, `mu3 z := mu (num (alg ho) z 3)`, and `UpperBand3Atlas z := {s : Signature 7 | ∃ x : Set.Iio o, mu4 z ≤ x ∧ x < γ z 4 ∧ sig z 7 x = s}` (no `Leveled` assumption, no `native_decide`, no `RoadFiniteProofOrder`). `[Lean]`

```lean
theorem upperBand3Atlas_seven_eq_canonical
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho) :
    UpperBand3Atlas z = (canonicalUpperBand3Atlas7 : Set (Signature 7))

theorem canonicalUpperBand3Atlas7_card :
    canonicalUpperBand3Atlas7.card = 3

theorem upperBand3Atlas_seven_eq
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho') :
    UpperBand3Atlas z = UpperBand3Atlas z'

theorem separating_not_in_mu4_gamma4_stage_seven
    {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
    {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
    (z : Self ho) (z' : Self ho')
    {x : Set.Iio o} (hlo : mu4 z ≤ x) (hhi : x < γ z 4) :
    sig z 7 x ∈ Atlas z' 7
```

Key stage-7 threshold and bridge theorems proved unconditionally in the same module `[Lean]`:
- `gamma_num16_three {o : Ordinal.{u}} {ho : IsSuccPrelimit o} (z : Self ho) : RealizeAbstractTables.gamma (alg ho) (num (alg ho) z 16) 3 = γ z 7` (proved purely algebraically in `A_8` without tabulating `A_8`).
- `act_num_three_mu4`, `act_num_twelve_mu4`: `(alg ho).act (num (alg ho) z 3) (mu4 z) = mu (num (alg ho) z 16)` and `(alg ho).act (num (alg ho) z 12) (mu4 z) = mu (num (alg ho) z 16)`.
- `act_num_three_lt_gamma_seven_iff`, `act_num_twelve_lt_gamma_seven_iff`: for all `x : Set.Iio o`, `3(x) < γ z 7 ↔ x < mu3 z` and `12(x) < γ z 7 ↔ x < mu3 z`.
- `act_num_four_lt_gamma_seven_iff`, `act_num_eight_lt_gamma_seven_iff`: for all `x : Set.Iio o`, `4(x) < γ z 7 ↔ x < mu4 z` and `8(x) < γ z 7 ↔ x < mu4 z`.
- `act_num_nineteen_lt_gamma_seven_iff`, `act_num_twentyeight_lt_gamma_seven_iff`, `act_num_thirtyfive_lt_gamma_seven_iff`, `act_num_fortyfour_lt_gamma_seven_iff`, `act_num_fiftytwo_lt_gamma_seven_iff`, `act_num_fiftysix_lt_gamma_seven_iff`: for `x < γ z 4`, each of `m(x) < γ z 7` (`m ∈ {19, 28, 35, 44, 52, 56}`) is equivalent to `x < mu4 z`.
- `act_num_two_lt_gamma_seven_iff`: for all `x : Set.Iio o`, `2(x) < γ z 7 ↔ x < (alg ho).act (num (alg ho) z 4) (sigma z)`, with `γ z 3 < 4(σ) < mu4 z`.

## 2. Scope Assessment

This settles **part of Row 12 (`RECOVER`)**: it proves unconditionally (for every limit rank `o` and strong mover `z : Self ho`) all stage-7 `[γ 3, γ 4)` mover thresholds and full stage-7 atlas rigidity on `[μ₄, γ 4)` (showing no stage-7 separating point can lie in `[μ₄, γ 4)`), while leaving the lower sub-band `[γ 3, μ₄)`, lower bands `[γ 2, γ 3)` at stage 7, and higher stages `k ≥ 8` open. `[Lean]`

## 3. What Is Still Open

1. **Stage 7 on `[γ 3, μ₄)`**: The exact threshold `4(σ) ∈ (γ 3, μ₄)` for `2(x) < γ 7` and the shared threshold `μ₄` for `{4, 8, 19, 28, 35, 44, 52, 56}` are proved `[Lean]`, but the full stage-7 signature classification on `[γ 3, 4(σ))` and `[4(σ), μ₄)` — in particular whether the 4-mover collision/ordering relations among `{2, 3, 4, 8, 12, 19, 28, 35, 44, 52, 56}` plus their `+64` shifts depend on `z` — remains open. `[hand]`
2. **Stage 7 on `[γ 2, γ 3)` and full `Atlas z 7 = Atlas z' 7`**: Even if `[γ 3, γ 4)` is rigid, `[γ 2, γ 3)` (where `1, 2, 3, 4, 6, 8, ...` interact) is not yet classified at stage 7, and the global `RECOVER` question (whether `Atlas z k = Atlas z' k` for all `k` or some `k` separates two movers) remains open. `[source]` (see `ROW-12-RECOVER.md`).

## 4. Verification & `#print axioms` Output

Checked with `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRecoverBandThreeSeven.lean` (exit code 0, zero warnings, zero `sorry`, zero `native_decide`). `[Lean]`

```text
'LogicUnity.CrossRepo.GeminiRecoverBandThreeSeven.gamma_num16_three' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandThreeSeven.act_num_three_mu4' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandThreeSeven.act_num_twelve_mu4' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandThreeSeven.act_num_four_lt_gamma_seven_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandThreeSeven.act_num_eight_lt_gamma_seven_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandThreeSeven.act_num_three_lt_gamma_seven_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandThreeSeven.act_num_twelve_lt_gamma_seven_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandThreeSeven.act_num_nineteen_lt_gamma_seven_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandThreeSeven.act_num_twentyeight_lt_gamma_seven_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandThreeSeven.act_num_thirtyfive_lt_gamma_seven_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandThreeSeven.act_num_fortyfour_lt_gamma_seven_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandThreeSeven.act_num_fiftytwo_lt_gamma_seven_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandThreeSeven.act_num_fiftysix_lt_gamma_seven_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandThreeSeven.act_num_two_lt_gamma_seven_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandThreeSeven.canonicalUpperBand3Atlas7_card' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandThreeSeven.upperBand3Atlas_seven_eq_canonical' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandThreeSeven.upperBand3Atlas_seven_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRecoverBandThreeSeven.separating_not_in_mu4_gamma4_stage_seven' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 5. Proof Architecture Summary

1. **Supremum equivariance (`act_sup_of_strict_sup`, `act_mu_eq_mu_app`)** `[Lean]`: Proves `g(μ(h)) = μ(g(h))` for any `g, h : Self ho` via order-isomorphism of `g` onto `range(g)` and cofinality of `j^n(crit j)`, yielding `3(μ) = μ₄`, `2(μ) = μ₃`, and `μ₄ < μ₃`.
2. **Kernel-verified `A_7` table (`a7_eq_value`)** `[Lean]`: Encodes `A_7` (`N = 128`) as a lookup table verified against `LaverTable.value 128` by pure `decide`, giving `act_ge_gamma_seven_of_a7_eq_top` and `act_app_lt_gamma_seven_iff_of_a7`.
3. **Pure-algebra `A_8` bridge (`gamma_num16_three`)** `[Lean]`: Proves `value 256 (16 * k) 16 = 16 * (k + 1)` for `1 ≤ k ≤ 7` directly from the Laver recurrence (avoiding an `A_8` table), yielding `γ(16, 3) = γ 7`.
4. **Stage-7 `[μ₄, γ 4)` classification (`upperBand3Atlas_seven_eq_canonical`)** `[Lean]`: On `[μ₄, γ 4)`, every letter not divisible by 16 and outside `{3, 12, 67, 76}` maps `x` to `≥ γ 7`; `16k` fixes `x`; `{3, 12, 67, 76}` collapse into 3 canonical signatures: `R8a` (`x ∈ [μ₄, μ₃) ∩ ran(3)`, where `3(x) = 12(x) = 67(x) = 76(x)`), `R8b` (`x ∈ [μ₄, μ₃) \ ran(3)`, witnessed by `μ₄ + γ 0`, where `3(x) = 67(x) < 12(x) = 76(x)`), and `R9` (`x ∈ [μ₃, γ 4)`, where only `16k` stays `< γ 7`).
