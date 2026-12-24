## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** claim DONE: module builds in the repo and passes the joint axiom audit (propext, Classical.choice, Quot.sound). Kept the memo's own grades: the targets it marks open stay open.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# RANK `(W)`: Unconditional Forest Right-Action and `ε₀`-Divisibility on `allNarrowSup n` / `allRankSup`, and General Width-5 `KeepsFive`/`Scales` Closure Laws

- **Date:** 2026-12-24
- **Claim:** `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-24-0301-gemini-rank-width-all-narrow-closure.md`
- **Target:** `BLOCKED-OPUS56.md` #3 / `ROADMAP.md` Active Target 1 (RANK `(W)`, components 4, 6, 8)
- **Lean deliverable:** `/srv/vault/_Inbox/gemini/logic-unity/GeminiRankWidthAllNarrowClosure.lean` (`module LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure`)
- **Verification:** Compiled cleanly with `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRankWidthAllNarrowClosure.lean` (exit code 0, zero warnings, zero `sorry`, zero `native_decide`; axioms verified below).

---

## 1. Summary of Results (All Graded `Lean-checked`)

### Part A — Unconditional Closure on All Valid (Possibly Unstable) Tapes

Previously, right-action and closure laws for `narrowSup n` (`n ≥ 6`) relied on `RawIsolatedProduct.add_isolated`, which requires `Stable U` (because `M` runs `fullcomp` across all suitable rows of `copied (inflate U D)`). Consequently, the unrestricted suprema `allNarrowSup n` (over all valid, possibly unstable width-`≤ n` tapes) and `allRankSup` had no unconditional divisibility or limit-ordinal closure laws.

The key observation is that `RawBLP.enc x 0 (U.length + 1)` for any forest `x : TrackA.F` consists exclusively of `nodeRow` rows (of width `≤ 6`) and reduces using only `.successor` and `.limit` transitions—`RawBLP.E_enc` requires **no** `Stable` hypothesis on the prefix `U`, only `U.length + 1 = i`, `3 ≤ i`, and `p < i`. Likewise, appending `nodeRow 0 (U.length + 1)` preserves `Valid` with width `≤ max (maxWidth U) 5` and adds `1` to the rank for *any* valid tape `U`.

All results below are **Lean-checked, unconditional in ZFC** (no `Stable`, `LinkedRanked`, `RankedFive`, or `Bare.Available` hypotheses):

1. **Exact width-4 calibration (`Lean-checked`)**:
   - `allNarrowRanks_four_eq`: `allNarrowRanks 4 = {0}`.
   - `allNarrowSup_eq_zero`: `∀ n ≤ 4, allNarrowSup n = 0`.
2. **Width-`≥ 5` successor and `+ ω` closure (`Lean-checked`)**:
   - `valid_append_succ_rank`: for any valid (possibly unstable) `U` with `HasRankRaw U α`, `U ++ [nodeRow 0 (U.length + 1)]` is valid and has rank `α + 1`.
   - `allNarrowRanks_succ_closed`, `allNarrowRanks_add_nat`, `allNarrowRanks_add_omega_le`, `lt_allNarrowSup_add_omega_le`: for all `n ≥ 5` and `γ < allNarrowSup n`, `γ + ω ≤ allNarrowSup n`.
   - `allNarrowSup_mod_omega` & `allNarrowSup_isSuccLimit`: for all `n ≥ 5`, `allNarrowSup n % ω = 0` and `Order.IsSuccLimit (allNarrowSup n)`.
   - `allRankSup_mod_omega`: `allRankSup % ω = 0`.
3. **Unconditional forest right-action and `ε₀`-divisibility for width `≥ 6` and `allRankSup` (`Lean-checked`)**:
   - `valid_append_enc`, `width_enc`: appending `enc x 0 (U.length + 1)` to any valid `U` preserves `Valid` and adds only rows of width `≤ 6`.
   - `hasRankRaw_append_enc`, `hasRankRaw_append_forest`: for any valid (possibly unstable) `U` with `HasRankRaw U α` and any `x : TrackA.F`, `U ++ enc x 0 (U.length + 1)` is valid and has exact rank `α + x.o`.
   - `allNarrowRanks_add_forest`, `allNarrowRanks_add_eps0_le`, `lt_allNarrowSup_add_eps0_le`: via `TrackA.iSup_PhiW : ⨆ j, (PhiW j).o = ε₀`, for all `n ≥ 6` and `γ < allNarrowSup n`, `γ + ε₀ ≤ allNarrowSup n`.
   - `allNarrowSup_mod_eps0` & `allNarrowSup_eq_eps0_mul_div`: for all `n ≥ 6`, `allNarrowSup n % ε₀ = 0` and `ε₀ * (allNarrowSup n / ε₀) = allNarrowSup n`.
   - `lt_allRankSup_add_eps0_le`, `allRankSup_mod_eps0`, `allRankSup_eq_eps0_mul_div`: `∀ γ < allRankSup, γ + ε₀ ≤ allRankSup`, `allRankSup % ε₀ = 0`, and `ε₀ * (allRankSup / ε₀) = allRankSup`.
   - **Gap-jump corollaries (`Lean-checked`)**:
     - `narrowSup_lt_allNarrowSup_add_eps0`: for `n ≥ 6`, if `narrowSup n < allNarrowSup n` then `narrowSup n + ε₀ ≤ allNarrowSup n`.
     - `allNarrowSup_lt_allRankSup_add_eps0`: for any `n`, if `allNarrowSup n < allRankSup` then `allNarrowSup n + ε₀ ≤ allRankSup`.

---

### Part B — General Width-5 `KeepsFive`/`Scales` Right-Action and Dichotomies Past `coreBound`

Define the `stem`-prefixed valid stable width-5 rank set and supremum:
- `stemNarrowRanks5 := {α : O | ∃ Q : Pat, Small (stem ++ Q) ∧ HasRankRaw (stem ++ Q) α}`
- `stemNarrowSup5 := sSup stemNarrowRanks5`

Because `Stages.startTape k = stem ++ Stages.pairs 2 3 4 k` (`startTape_eq_stem`), every `startRank k` lies in `stemNarrowRanks5`, giving unconditionally:
`coreBound ≤ nativeStartSup ≤ stemNarrowSup5 ≤ narrowSup 5`.

For any `S : ℕ → ℕ → Pat` satisfying `KeepsFive S` and `Scales S g`, the width-5 extension `ext5 Q S := Product.ext Q S` satisfies:
- `ext5_small` (`Lean-checked`, unconditional): `Small (stem ++ Q) → KeepsFive S → Small (ext5 Q S)`.
- `ext5_rank_lower` (`Lean-checked`, unconditional): if `HasRankRaw (stem ++ Q) a` and `HasRankRaw (ext5 Q S) y`, then `a + g ≤ y`.

Instantiating `S` with `RankWidthPowers.tower k` (whose scaling value is `ε₀ ↑↑ (k + 1)` with supremum `ε₁`) yields:

1. **Unconditional dichotomies past `startRank k` and `coreBound` (`Lean-checked`, unconditional in ZFC)**:
   - `stemNarrowRanks5_add_eps1_or_unranked`: for any `Small (stem ++ Q)` of rank `a`, either `a + ε₁ ≤ stemNarrowSup5` (hence `a + ε₁ ≤ narrowSup 5`), or `∃ k, ¬ Ranked (ext5 Q (tower k))` (with `Small (ext5 Q (tower k))`).
   - `startRank_add_eps1_or_unranked`: for every `k : ℕ`, either `startRank k + ε₁ ≤ stemNarrowSup5` (hence `startRank k + ε₁ ≤ narrowSup 5`), or `∃ m, ¬ Ranked (ext5 (Stages.pairs 2 3 4 k) (tower m))`.
   - `coreBound_add_eps1_or_unranked`: either `coreBound + ε₁ ≤ stemNarrowSup5` (and `coreBound + ε₁ ≤ narrowSup 5`), or `∃ m, ¬ Ranked (ext5 (Stages.pairs 2 3 4 2) (tower m))`. This strictly upgrades A-R2403 (`RankWidthArrowBound.five_or_unranked`, which only gave `ε₁ ≤ narrowSup 5 ∨ ∃ U, Small U ∧ ¬ Ranked U`).
   - `stemNarrowSup5_mod_eps1_or_not_rankedFive`: either `(stemNarrowSup5 % ε₁ = 0 ∧ (∀ γ < stemNarrowSup5, γ + ε₁ ≤ stemNarrowSup5) ∧ coreBound + ε₁ ≤ narrowSup 5)` or `¬ RankedFive`.
2. **Conditional closure under `RankedFive` or `Bare.Available` (`Lean-checked`, conditional)**:
   - `stemNarrowSup5_scales_closed`: assuming `RankedFive`, for any `KeepsFive S` with `Scales S g` and any `γ < stemNarrowSup5`, `γ + g ≤ stemNarrowSup5` (and if `0 < g`, `stemNarrowSup5 % g = 0`).
   - `stemNarrowSup5_mod_eps1_of_rankedFive` / `stemNarrowSup5_mod_eps1_of_available`: assuming `RankedFive` (or `Bare.Available`), `stemNarrowSup5 % ε₁ = 0`, `∀ γ < stemNarrowSup5, γ + ε₁ ≤ stemNarrowSup5`, `∀ k, startRank k + ε₁ ≤ stemNarrowSup5`, and `coreBound + ε₁ ≤ narrowSup 5`.

---

## 2. Plain Statement of Limitations (Where Results Are Weaker Than They Look)

1. **`ε₀`-divisibility vs. stronger closure on unrestricted valid tapes**: Part A establishes `+ ε₀` closure (`allNarrowSup n % ε₀ = 0` for `n ≥ 6`, `allRankSup % ε₀ = 0`), **not** additive principality (`∀ α < β, α + α < β`), multiplicative closure (`× ω`), or `ε`-number closure on `allNarrowSup n` / `allRankSup`. For *stable* tapes `narrowSup n` (`n ≥ 6`), stronger closure (`linkedSup n ∣ narrowSup n`, etc.) was already known via `RawIsolatedProduct.add_isolated`; the contribution of Part A is removing `Stable U` so that `allNarrowSup n` and `allRankSup` inherit exact `+ ε₀` closure unconditionally.
2. **`stemNarrowSup5` vs. full `narrowSup 5`**: In Part B, the `ε₁`-divisibility and general `KeepsFive`/`Scales` closure laws apply to `stemNarrowSup5` (valid stable width-5 tapes beginning with `stem`), **not** directly to arbitrary valid stable width-5 tapes in `narrowSup 5`, because `RankWidthMarker.pin` / `RankWidthPowers.tower` address row `3` (`nodeRow 0 3`) of `stem`. They do yield `coreBound + ε₁ ≤ narrowSup 5` (or an explicit unranked width-5 tape) unconditionally, because `Stages.startTape 2` starts with `stem`.
3. **Conditional vs. unconditional width-5 closure**: The non-dichotomy forms (`stemNarrowSup5_scales_closed`, `stemNarrowSup5_mod_eps1_of_rankedFive`, `stemNarrowSup5_mod_eps1_of_available`) are conditional on `RankedFive` (or `Bare.Available`). Also, `nativeStartSup + ε₁ ≤ stemNarrowSup5` is only implied if `nativeStartSup < stemNarrowSup5` (which is open); unconditionally (under `RankedFive`) we get `∀ k, startRank k + ε₁ ≤ stemNarrowSup5` and `coreBound + ε₁ ≤ narrowSup 5`.
4. **No resolution of `(W)` or upper bounds**: Neither Part A nor Part B resolves `(W)` (whether `∃ n, stableSup ≤ allNarrowSup n`), nor proves an upper bound on `narrowSup 6` or `R`.

---

## 3. Verbatim `#print axioms` Output

Command:
```bash
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRankWidthAllNarrowClosure.lean
```

Output (exit code 0, zero warnings):
```text
'LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.allNarrowSup_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.valid_append_succ_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.allNarrowSup_mod_omega' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.allNarrowSup_isSuccLimit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.allRankSup_mod_omega' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.valid_append_enc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.hasRankRaw_append_enc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.hasRankRaw_append_forest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.allNarrowSup_mod_eps0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.allNarrowSup_eq_eps0_mul_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.allRankSup_mod_eps0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.allRankSup_eq_eps0_mul_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.narrowSup_lt_allNarrowSup_add_eps0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.allNarrowSup_lt_allRankSup_add_eps0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.ext5_small' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.ext5_rank_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.startRank_add_eps1_or_unranked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.coreBound_add_eps1_or_unranked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.stemNarrowSup5_mod_eps1_or_not_rankedFive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.stemNarrowSup5_scales_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.stemNarrowSup5_mod_eps1_of_rankedFive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthAllNarrowClosure.stemNarrowSup5_mod_eps1_of_available' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
