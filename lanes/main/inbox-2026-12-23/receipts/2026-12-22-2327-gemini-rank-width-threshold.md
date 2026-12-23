# RANK (Active 2): Arbitrary-Width `NoSuitable` Rank-Zero Law, Exact `narrowSup n` Calibration (`n ≤ 4`), Sharp Width-5 Threshold, and Finite-Rank Bound for Width-≤5 Step-0 Suitable Tapes

- **Date**: 2026-12-22 23:27 CST
- **Target**: `ROADMAP.md` Active 2 (**RANK**, width-compression `(W)` / `narrowSup n` and `Reaches n` calibration)
- **Claim file**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-22-2327-gemini-rank-width-threshold.md`
- **Lean deliverable**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiRankWidthThreshold.lean` (`LogicUnity.CrossRepo.GeminiRankWidthThreshold`)
- **Build command**: `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRankWidthThreshold.lean` (exit 0, zero warnings, zero errors, no `sorry`, no `native_decide`)

## Summary of Results

All claims below proved in `GeminiRankWidthThreshold.lean` carry grade `[lane]`; cited repository theorems carry grade `[Lean]`.

### 1. Arbitrary-width `NoSuitable` rank-zero law `[lane]`

Define `NoSuitable (p : Pat) : Prop := ∀ r ∈ p, suitable r.1 = false` — no row of `p` has odd length `≥ 5`. Rows of length `≤ 3` and arbitrary even lengths (`4, 6, 8, …`, including `.limit` rows of length `6`) are allowed.

Because `ap` preserves row length (`ap_length`), `copiedWith` and `copied` preserve row lengths and step numbers (`copiedWith_mem_length`, `copied_mem_length`), and `Estep` appends only length-3 triples `[a, b, c]` (`suitable_triple`), `NoSuitable` is closed under `dropLast`, `copied`, `M` (with `M p = copied p`), `Estep`, `Eiter`, `E`, and `StepR rawStep`, implies `Stable p` (`NoSuitable.stable`), and excludes `Raw.case p = .successor` (`NoSuitable.case_ne_succ`). Consequently:

- `rank_zero_of_noSuitable` `[lane]`: `NoSuitable p → HasRankRaw p α → α = 0`. Unconditional (no `Valid`, `Stable`, width, or display hypothesis; holds even when `.limit` rows of length 6 are present).
- `noSuitable_acc_completionStep` `[lane]`: every `NoSuitable` tape has zero `CompletionStep` predecessors (`NoSuitable.not_completionStep`) and is unconditionally `Acc CompletionStep`.
- `noSuitable_ranked_zero_of_ineffable` `[lane]`: conditional on `∀ n : ℕ, ∃ κ : Cardinal.{u}, Ineffable κ n`, every valid `NoSuitable` tape satisfies `HasRankRaw p 0` (via `SubtleReflection.ranked_iff_completion_acc` `[Lean]`).
- `limitZeroWitness` `[lane]`: concrete valid (`by decide`), `Stable`, `NoSuitable` tape of width `6` (`[([0, 1, 2], 1), ([0, 1, 2, 3], 1), ([1, 2, 3, 4], 1), ([0, 1, 2, 3, 4, 5], 3)]`) with `Raw.case limitZeroWitness = .limit` (`by decide`), yet every rank it can receive is `0` (`limitZeroWitness_rank_zero`). This isolates why `.limit` rows alone do not raise rank above `0`: without a `suitable` row, `E` cannot manufacture one.

### 2. Exact calibration of `narrowSup n` for `n ≤ 4`, unconditional `¬ Reaches n`, and sharp width-5 threshold `[lane]`

Every tape of width `≤ 4` satisfies `NoSuitable` (`noSuitable_of_width_four`). Combining this with the base prefix `([0, 1, 2, 3], 1) ∈ p` for valid tapes (`mem_base_row2`) and `RankWidth.width_five_lower : ε₀ ≤ narrowSup 5` `[Lean]` plus `RoadRankC.narrow_le 5 : narrowSup 5 ≤ stableSup` `[Lean]`:

- `rank_zero_of_width_four` `[lane]`: every ranked tape with all rows of length `≤ 4` has rank `0`.
- `narrowRanks_lt_four_empty` `[lane]`: `narrowRanks n = ∅` for `n < 4`.
- `narrowRanks_four_eq` `[lane]`: `narrowRanks 4 = {0}`.
- `narrowSup_eq_zero` `[lane]`: `narrowSup n = 0` for all `n ≤ 4` (unconditional).
- `not_reaches_le_four` `[lane]`: `¬ Reaches n` for all `n ≤ 4` (unconditional — removes any display hypothesis needed for `n ≤ 4` by using `0 < ε₀ ≤ narrowSup 5 ≤ stableSup`).
- `width_five_sharp_threshold` `[lane]`: `(∀ n ≤ 4, narrowSup n = 0 ∧ ¬ Reaches n) ∧ ε₀ ≤ narrowSup 5`. Width `5` is therefore the exact threshold where nonzero ranks (and immediately `≥ ε₀`) appear.

### 3. Finite-rank bound for width-≤5 step-0 suitable tapes `[lane]`

Define `NoGenStep5 (p : Pat) : Prop := ∀ r ∈ p, r.1.length ≤ 5 ∧ (suitable r.1 = true → r.2 = 0)`. At width `≤ 5`, `.limit` rows (length `6`) are excluded (`NoGenStep5.case_ne_limit`), and any `suitable` row with step `0` makes `fullcomp` a no-op (`fullcomp_step_zero`), so `M p = copied p` (`NoGenStep5.M_eq_copied`) and `NoGenStep5` is closed under `dropLast`, `copied`, and `M`. Therefore:

- `rank_lt_omega_of_noGenStep5` `[lane]`: `NoGenStep5 p → HasRankRaw p α → α < ω`.

Thus any width-5 tape achieving infinite rank (and in particular the `ε₀` seed of `RankWidthSeed.lean` `[Lean]`) must contain a `suitable` (length-5) row with positive step (`r.2 ≥ 1`) so that genuine `fullcomp` can fire and introduce length-6 `.limit` rows or higher-order growth.

## Scope & Honest Limitations

- **What is unconditional**: `rank_zero_of_noSuitable`, `noSuitable_acc_completionStep`, `rank_zero_of_width_four`, `narrowRanks_lt_four_empty`, `narrowRanks_four_eq`, `narrowSup_eq_zero`, `not_reaches_le_four`, `width_five_sharp_threshold`, `rank_lt_omega_of_noGenStep5`, and `limitZeroWitness_*` are all completely unconditional (no large-cardinal assumption, no rank-existence assumption, no display assumption).
- **What is conditional**: `noSuitable_ranked_zero_of_ineffable` assumes `∀ n : ℕ, ∃ κ : Cardinal.{u}, Ineffable κ n` (via `ranked_iff_completion_acc`) to obtain rank existence (`HasRankRaw p 0`) rather than just uniqueness (`HasRankRaw p α → α = 0`).
- **What remains open in RANK `(W)`**: This settles the exact width threshold (`n ≤ 4` vs. `n = 5`) and isolates the syntactic trigger (`suitable` row with step `≥ 1`) needed to break out of `< ω` at width `5`. It does **not** decide `(W)` (`∃ n, Reaches n`) at widths `n ≥ 5`, nor does it establish a new upper bound for `narrowSup 5` or `narrowSup 6` (where `narrowSup 6 ≤ b₇` from `RoadRankCSix.lean` `[Lean]` remains the current upper bound).

## Verbatim `#print axioms` Output

```text
'LogicUnity.CrossRepo.GeminiRankWidthThreshold.rank_zero_of_noSuitable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthThreshold.noSuitable_acc_completionStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthThreshold.noSuitable_ranked_zero_of_ineffable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthThreshold.rank_zero_of_width_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthThreshold.narrowRanks_lt_four_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthThreshold.narrowRanks_four_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthThreshold.narrowSup_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthThreshold.not_reaches_le_four' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthThreshold.width_five_sharp_threshold' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthThreshold.rank_lt_omega_of_noGenStep5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthThreshold.limitZeroWitness_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthThreshold.limitZeroWitness_rank_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
