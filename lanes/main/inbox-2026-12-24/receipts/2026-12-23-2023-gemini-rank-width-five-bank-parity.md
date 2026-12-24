## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** claim DONE: module builds in the repo and passes the joint axiom audit (propext, Classical.choice, Quot.sound). Kept the memo's own grades: the targets it marks open stay open.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# RANK (W): Width-5 Bank Replay, Necessary Width Spikes, and Raw Width/Parity Dynamics

- **Date**: 2026-12-23 20:29 CST
- **Target**: Item #3 of `/srv/vault/projects/logic-unity/lanes/main/BLOCKED-OPUS56.md` (`ROADMAP.md` Active Target 1, **RANK (W)**, Components 4, 6, 8)
- **Claim file**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-23-2023-gemini-rank-width-five-bank-parity.md`
- **Lean deliverable**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiRankWidthFiveBankParity.lean` (module `LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity`)
- **Build command**: `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRankWidthFiveBankParity.lean` (exit code 0, zero warnings, zero `sorry`, zero `native_decide`, standard axioms only)

---

## Executive Summary

This memo reports two concrete advances and one clean refutation for **RANK (W)** at the threshold width `W = 5`:

1. **Lowering Dot's width-6 bank-replay and necessary-spike theorems unconditionally to width 5 (Lean-checked)**:
   In `DotRankWidthUpperLive`, `DotRankWidthCompressionGenerated`, and `DotRankWidthCompressionBank`, the only row of length `6` in the input tape (when the donor bank `D` itself has width `≤ 5`) is the terminal driver `drive x = ([3, 4, x, x+1, x+2, x+3], 2)`. Replacing `drive x` with the length-5 driver
   $$\text{drive5}(x) := ([4, x, x+1, x+2, x+3], 2)$$
   produces a valid, strictly `Stable` tape `input5 n D` of width `≤ 5` (whenever `Bounded 5 D`) whose `copied` output and `M` child are **literally identical** to `DotRankWidthCompressionBank.input n D`. Consequently:
   - `HasRankRaw (input5 n D) a ↔ HasRankRaw (input n D) a` holds unconditionally for every `Bank n D` (`input5_rank_iff`).
   - All four width-6 theorems drop unconditionally to **width 5**:
     - `unbounded_one_move_five`: one `M` step from a valid, stable width-5 tape reaches arbitrary row width `7 + 2 * w`.
     - `unbounded_live_five`: one `M` step from a valid, stable width-5 tape reaches a copyable child with `> w` live external registers.
     - `necessary_spike_five`: for every `w`, a valid, stable width-5 tape reaches in one `M` step a copied call for which *every* same-cut, same-copy replacement has width `> w`.
     - `actual_bank_replay_five`: for any width-5 `Bank (n + 1) D`, a valid, stable width-5 tape `input5 (n + 1) D` generates `wide (n + 1) D` in one `M` step, whose next literal copy replays `D` verbatim with the exact `registerMove (n + 1) D` register action.

2. **Refutation of the naive `NoEvenGeSix` cone-invariance hypothesis, and sharp characterization of width/parity dynamics (Lean-checked)**:
   Our initial claim hypothesized that `NoEvenGeSix P := ∀ r ∈ P, r.1.length ≤ 5 ∨ r.1.length % 2 = 1` might be invariant across raw cones starting from width-5 tapes. That hypothesis is **false**:
   - `dropLast`, `copied`, `Estep`, `Eiter`, and `E` strictly preserve every width bound `Bounded n` (`n ≥ 3`) and `NoEvenGeSix` (`copied_bounded`, `copied_noEvenGeSix`, `E_bounded`, `E_noEvenGeSix`).
   - However, `comp p i T` on any suitable row `s` with `l < s.length` and `T ≠ []` necessarily inserts an intermediate row (`r = 0`) of **even** length `s.length + 1 ≥ 6` alongside a terminal row of **odd** length `s.length + 2 * T.length ≥ 7` (`comp_introduces_even_and_odd`, `comp_breaks_noEvenGeSix`).
   - Explicitly, `RankWidth.seed` is valid, stable, and width `5` (`NoEvenGeSix`), yet one `M` step produces `RankWidth.first`, which contains the `.limit` row `nodeRow 4 5` of even length `6` (`seed_refutes_noEvenGeSix_invariance`).
   - Thus `fullcomp` (inside `M`) is the **sole** raw mechanism that can increase row width above `5` or introduce even-length rows `≥ 6`.

---

## Graded Claims Table

| # | Claim | Grade | Lean Theorem / Reference |
|---|---|---|---|
| 1 | `ap` preserves row length whenever it succeeds. | **Lean-checked** | `ap_length_eq` |
| 2 | `dropLast` and `copied` preserve every row-length predicate `Φ : ℕ → Prop` (in particular `Bounded n` and `NoEvenGeSix`). | **Lean-checked** | `dropLast_preserves_rowLen`, `copied_preserves_rowLen`, `copied_bounded`, `copied_noEvenGeSix` |
| 3 | `Estep`, `Eiter`, and `E` preserve `Bounded n` for all `n ≥ 3` and preserve `NoEvenGeSix`. | **Lean-checked** | `Estep_bounded`, `Eiter_bounded`, `E_bounded`, `E_noEvenGeSix` |
| 4 | For `p[i-1]? = some (s, l)` with `suitable s = true`, `l < s.length`, `T ≠ []`, `comp p i T` necessarily produces an even-length row of length `s.length + 1 ≥ 6` and an odd-length row of length `s.length + 2 * T.length ≥ 7`, breaking `NoEvenGeSix`. | **Lean-checked** | `comp_introduces_even_and_odd`, `comp_breaks_noEvenGeSix` |
| 5 | `NoEvenGeSix` is **not** cone-invariant under `M`: `RankWidth.seed` (valid, stable, width 5) steps in one `M` move to `RankWidth.first`, which contains `nodeRow 4 5` of even length `6`. | **Lean-checked** | `seed_refutes_noEvenGeSix_invariance` |
| 6 | `DotRankWidthUpperLive.pre n` already satisfies `Bounded 5 (pre n)`. | **Lean-checked** | `pre_width_five` |
| 7 | `input5 n D := before n D ++ [drive5 (b n D)]` is `Valid`, strictly `Stable`, and `Bounded 5` (whenever `Bounded 5 D`). | **Lean-checked** | `input5_valid`, `input5_stable`, `input5_width` |
| 8 | `copied (input5 n D) = some (before n D ++ [wake (b n D)])`, `case (input5 n D) = .M`, and `M (input5 n D) = some (child n D)`. | **Lean-checked** | `copy_input5`, `input5_tag`, `move5` |
| 9 | Unconditional exact rank equality: `HasRankRaw (input5 n D) a ↔ HasRankRaw (input n D) a` for every `Bank n D`. | **Lean-checked** | `input5_rank_iff` |
| 10 | Width-5 unbounded one-move width spike (`7 + 2 * w`). | **Lean-checked** | `unbounded_one_move_five` |
| 11 | Width-5 unbounded live external register spike (`> w` live external names in one `M` move). | **Lean-checked** | `unbounded_live_five` |
| 12 | Width-5 necessary spike: for every `w`, an initially width-5 valid stable tape reaches in one `M` move a copied call where every same-cut, same-copy replacement has width `> w`. | **Lean-checked** | `necessary_spike_five` |
| 13 | Width-5 arbitrary bank replay: for any width-5 `Bank (n + 1) D`, `input5 (n + 1) D` (width `≤ 5`) generates `wide (n + 1) D` in one `M` move and literally replays `D` with `registerMove (n + 1) D`. | **Lean-checked** | `actual_bank_replay_five` |
| 14 | `DotRankWidthCompressionContinuation.input n D` (`repeated_wide`) is *not* immediately width-5 via `drive5` alone, because its `before n D` already embeds `nodeRow (b n D) (b n D + 1)` of length `6`. | **Hand proof** (by inspection of `DotRankWidthCompressionContinuationCore.lean`) | — |
| 15 | Whether `narrowSup 5 = narrowSup 6` (or whether `narrowSup W` stabilizes at `W = 5` or grows strictly with `W`) remains open. | **Open / Conjecture** | — |

---

## Honest Limitations & Scope

- **RANK (W) remains open.** This deliverable does not determine the exact ordinal value of `narrowSup 5` or prove/disprove `narrowSup 5 = narrowSup 6` or `narrowSup W < H`.
- **Literal copy-compression vs. rank compression.** As in Dot's width-6 handoff (`2026-12-22-1456-dot-rank-width-compression-handoff.md`), `necessary_spike_five` and `actual_bank_replay_five` obstruct *literal same-cut, same-copy* width compression starting already at the threshold width `W = 5`; they do not rule out rank-preserving (ordinal-quotient) compression.
- **Continuation file (`DotRankWidthCompressionContinuation`).** Because `DotRankWidthCompressionContinuationCore.before` explicitly places the native `.limit` row `nodeRow (b n D) (b n D + 1)` (length `6`) into the starting tape, `drive5` alone does not lower `repeated_wide` to width 5. Lowering `repeated_wide` to width 5 would require generating that `.limit` continuation via an initial `M` completion step (just as `RankWidth.seed` generates `nodeRow 4 5`), which is left for future work.
- **No repository files were modified.** All outputs are delivered exclusively to `/srv/vault/_Inbox/gemini/logic-unity/`.

---

## Verbatim `#print axioms` Output

From `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiRankWidthFiveBankParity.lean`:

```text
'LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity.ap_length_eq' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity.copied_bounded' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity.copied_noEvenGeSix' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity.E_bounded' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity.E_noEvenGeSix' depends on axioms: [propext, Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity.comp_introduces_even_and_odd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity.comp_breaks_noEvenGeSix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity.seed_refutes_noEvenGeSix_invariance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity.pre_width_five' depends on axioms: [propext]
'LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity.input5_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity.input5_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity.input5_width' depends on axioms: [propext]
'LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity.copy_input5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity.move5' depends on axioms: [propext, Classical.choice, Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity.input5_rank_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity.unbounded_one_move_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity.unbounded_live_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity.necessary_spike_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiRankWidthFiveBankParity.actual_bank_replay_five' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
