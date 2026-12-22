# W7 — Wilken 2021 §2.3 (`π` on `·̄`/`fineLoc`/`ζ`, Lemma 2.51, Def 2.45 `Tτ↾α`/`ι_{τ,α}`/`λ^τ_α`, Lemmas 2.46(a)–2.48)

Session date: 2026-12-16 (Opus 5.5 high, 80 turns, 32m54s; hit 5-hour subscription limit right after finishing both Lean files; finalized with deprecation fix + `#print axioms` verification by coordinator).

## Files created

| file | lines | public theorems | content |
|---|---|---|---|
| `lean/LogicUnity/CrossRepo/Wilken2021BaseFine.lean` | 1,038 | 42 | **Lemma 2.44 / 2.50.2** (`π` commutes with `lvl`, `% Ω₁`, `lastSplit`, `IsSupPt`, `bar`, `fineLoc`, `log`, `logend`, `zetaDeg`), **Lemma 2.51** (`ω^ζ`, `ζ`, `ᾱ`, `π(ω^ζ) = ω^{π ζ}`) |
| `lean/LogicUnity/CrossRepo/Wilken2021Iota.lean` | 959 | 48 | **Def 2.45** (`TRestr`, `IT`, `iotaT`, `iotaInv`, `alphaPlus`, `lambdaOp`), **Lemma 2.46(a)** (`(<,+)`-isomorphism `Tτ↾α ≃ Tα`), **Lemma 2.47** (`ι_{τ,γ} = π_{γ,α} ∘ ι_{τ,α}` & image `Tα[γ]`), **Lemma 2.48(a)** (`λ = 0 ↔ ¬ IsLimP`), **Lemma 2.48(b,e)** (non-`ε` & conditional `Δ > 0`) |

Total: **1,997 lines, 90 public theorems**.

## Verification
- `grep -rnE '\b(sorry|admit|native_decide|set_option)\b|^axiom\b'` → 0 matches.
- `lake build LogicUnity.CrossRepo.Wilken2021BaseFine LogicUnity.CrossRepo.Wilken2021Iota` → `Build completed successfully (965 jobs)`, **0 warnings/errors** on both files.
- All **90** `#print axioms` checks (`42 + 48`) depend strictly on `[propext, Classical.choice, Quot.sound]`.

## Grading
- **`[Lean]`**:
  - Full Lemma 2.44 & Lemma 2.50.2 (`bar`, `fineLoc`, `log`, `logend`, `zetaDeg` commutation under `BT` for `1 < Ω 0, 1 < Ω' 0` / `σ, τ ∈ E`).
  - Full Lemma 2.51 (`lemma_2_51`, `lemma_2_51_zeta`, `lemma_2_51_zeta'`, `lemma_2_51_bar`, `lemma_2_51_comm`).
  - Def 2.45 (`TRestr`, `IT`, `iotaT`, `iotaInv`, `alphaPlus`, `lambdaOp`), Lemma 2.46(a) `(<,+)`-isomorphism (`IT.iso`, `iotaT_lt_iff`, `iotaT_add`, `iotaT_theta`), full Lemma 2.47 (`lemma_2_47`, `lemma_2_47_image`), Lemma 2.48(a) (`lambdaOp_eq_zero_iff`), Lemma 2.48(b) & 2.48(e) in the `argD = 0` case (`lambdaOp_lt_alphaPlus_of_not_eps`, `lambdaOp_base_comm`) and conditional on `ι_{τ,α}(Δ) < α⁺` (`lambdaOp_lt_alphaPlus`).
- **`[open]`** (interrupted by 5-hour limit before reaching):
  - `iotaT_argD_lt_alphaPlus`: `ι_{τ,α}(Δ) < α⁺` for `Δ > 0` (completing Lemma 2.46(a) and unconditional Lemma 2.48(b,e) for `Δ > 0`).
  - Semantic translation on `[α, α⁺)` (`Tτ↾α⁺ = Tα↾α⁺`, `α⁺ = ϑα(ι_{τ,α}(Δ))`), Lemma 2.48(d), Lemma 2.49, and Lemma 2.50(1,3,4).
