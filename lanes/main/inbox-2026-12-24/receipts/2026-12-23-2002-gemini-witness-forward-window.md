## Disposition

- **Date:** 2026-12-24
- **Harness:** Claude Code (Opus 5.5), inbox filing claim `claims/2026-12-24-0340-claude-inbox-filing.md`
- **Status:** integrated
- **Reason:** claim DONE: module builds in the repo and passes the joint axiom audit (propext, Classical.choice, Quot.sound). Kept the memo's own grades: the targets it marks open stay open.
- **Record:** `projects/logic-unity/lanes/main/inbox-2026-12-24/README.md`

# WITNESSES (F): MaxGood Decomposition, Finite-Level Triple-Free Gaps, FirstFork Ordering, and Floor Separation

- **Date**: 2026-12-23 (CST)
- **Claim**: `/srv/vault/_Inbox/gemini/logic-unity/claims/2026-12-23-2002-gemini-witness-forward-window.md`
- **Target**: Active Target 2 (`ROADMAP.md`) / Item #2 & #8 (`BLOCKED-OPUS56.md`) — **WITNESSES (F)**: forward completion in `RealizeCompletion.Raised` (`Window q d n (d - 1)` for `4 * d ≤ n`, A-R2457), building directly on `LogicUnity.CrossRepo.GeminiWitnessForwardBand`.
- **Lean Deliverable**: `/srv/vault/_Inbox/gemini/logic-unity/GeminiWitnessForwardWindow.lean` (`LogicUnity.CrossRepo.GeminiWitnessForwardWindow`)
- **Build Command**: `/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiWitnessForwardWindow.lean` (`EXIT=0`, zero warnings, zero `sorry`, zero `native_decide`)

---

## 1. Plain-Language Status and Limitations

- **General WITNESSES (F) (`DyadicTests.Universal H`) and universal `Window q d n (d - 1)` (`4 * d ≤ n`) remain OPEN.** This memo does **not** prove or refute `DyadicTests.Universal H`.
- **What is proved (Lean-checked)**: Four structural reductions and refutation criteria on `Window q d n i`, `Contest q d p i`, `MaxGood q d i p g`, `Latest q d p z x`, and `FirstFork q d z₀` in `RealizeCompletion.Raised` (all conditional on `AppDyadicCritical.Leveled` where `H : Leveled` is taken, and restricted to the `Raised` family, except the purely arithmetic `base_mono` and the `FirstFork` triple-ordering lemmas which require only `Frame q d`).
- **What is weaker than it looks**:
  - `refute_universal_of_split_above_maxGood` and `refute_universal_of_low_top_lt` give sharp *sufficient conditions* to refute `DyadicTests.Universal H`, but we do **not** yet exhibit a concrete `(q, d, n)` realizing either hypothesis under `Leveled`.
  - The finite Laver-table example in Section 4 (`x = 18` vs `y = 34` in `A_9` for `0 ↦ 0, 1 ↦ 2, 3 ↦ 8`) shows the exact residue-quotient mechanism failing at the top of a window in a **non-raised** toy pin pattern (`3` is not a power of 2 and `[0, 1, 3, 2, 8]` is not a valid stride-2 row); it is **not** a counterexample to `Raised` or `DyadicTests.Universal H`.

---

## 2. Graded Summary of Results

### Section 1: Exact `MaxGood` Decomposition of `Contest` and `Window` (**Lean-checked**)

Define `GoodLow q d i z y := Low q d z y ∧ Base q d i y`, `BadLow q d i z x := Low q d z x ∧ ¬ Base q d i x`, `HasGood q d i z := ∃ y, GoodLow q d i z y`, `HasBad q d i z := ∃ x, BadLow q d i z x`, and
`MaxGood q d i p g := 2^(q + (d + d)) ≤ g ∧ g ≤ p ∧ HasGood q d i g ∧ ∀ t, g < t → t ≤ p → ¬ HasGood q d i t`.

| Theorem | Grade | Statement / Role |
|---|---|---|
| `MaxGood.unique` | Lean-checked | Uniqueness of `g` satisfying `MaxGood q d i p g`. |
| `seed_goodLow` | Lean-checked | Under `Range q d n` and `H : Leveled`, `seed q d` is a `GoodLow` at the floor `2^(q + (d + d))` for all `i < d`. |
| `exists_maxGood` | Lean-checked | For any `p ≥ 2^(q + (d + d))` and `i < d`, there exists `g` with `MaxGood q d i p g`. |
| `contest_iff_maxGood` | Lean-checked | Exact equivalence: `Contest q d p i` holds iff (1) no `HasBad q d i z` exists for `g < z ≤ p`, and (2) at `g` itself, every `BadLow q d i g x` has a `GoodLow q d i g y` with `y < x`. |
| `window_iff_maxGood` | Lean-checked | Exact equivalence: `Window q d n i` holds iff (1) no `HasBad q d i z` exists for `max (2^(q+n-1)) g < z ≤ 2^(q+n)`, and (2) if `2^(q+n-1) < g`, every `BadLow q d i g x` has a `GoodLow q d i g y` with `y < x`. |
| `latest_eq_maxGood_of_base` | Lean-checked | If `Latest q d p z x`, `MaxGood q d i p g`, and `Base q d i x`, then `z = g`. |

### Section 2: Finite-Level `Triple` Jump Laws and Triple-Free Gaps (**Lean-checked**)

Previously, `Range.before_any` (`RealizeCompletionRaisedPersistent.lean`) hid the target height behind an existential threshold `∃ N, ∀ p > N`. Here we extract the exact pointwise finite-level `Triple` step for both good and bad jumps via `Slice.retract`:

| Theorem | Grade | Statement / Role |
|---|---|---|
| `base_mono` | Lean-checked | Unconditional arithmetic monotonicity: `j ≤ i → Base q d i x → Base q d j x`. |
| `Range.jump_same_of_triple` | Lean-checked | Given `Slice q d z x` (`2^(q+(d+d)) ≤ z < p`), if `Triple (actN (z+1) (shiftWord (x-1)) (2^(q+d)-1)) z p`, then `∃ t ∈ (z, p], ∃ y, Low q d t y ∧ Same q d x y`. |
| `maxGood_no_good_triple` | Lean-checked | At `MaxGood q d i p g`, for every `GoodLow q d i g y` and every `t ∈ (g, p]`, `¬ Triple (actN (g+1) (shiftWord (y-1)) (2^(q+d)-1)) g t`. |
| `Range.bad_jump_of_triple` | Lean-checked | Given `2^(q+(d+d)) ≤ z < p`, `2 ≤ i < d`, and `Triple (2^(q+d+i)) z p`, there exist `t ∈ (z, p]` and `x` with `Low q d t x ∧ BreakAt q d i x`. |
| `latest_no_split_triple` | Lean-checked | Unconditional at `Latest q d p z x`: for all `2 ≤ i < d` and `t ∈ (z, p]`, `¬ Triple (2^(q+d+i)) z t`. |
| `latest_no_same_triple` | Lean-checked | Unconditional at `Latest q d p z x`: for all `Slice q d z y` and `t ∈ (z, p]`, `¬ Triple (actN (z+1) (shiftWord (y-1)) (2^(q+d)-1)) z t`. |
| `contest_no_split_triple_above_maxGood` | Lean-checked | Under `Contest q d p (d - 1)` (`3 ≤ d`) and `MaxGood q d (d - 1) p g`, no `2 ≤ i < d` and `t ∈ (g, p]` satisfy `Triple (2^(q+d+i)) g t`. |
| `refute_universal_of_split_above_maxGood` | Lean-checked | Contrapositive refutation criterion: if `MaxGood q d (d - 1) (2^(q+n)) g` and `∃ i ∈ [2, d), ∃ t ∈ (g, 2^(q+n)], Triple (2^(q+d+i)) g t`, then `¬ Contest q d (2^(q+n)) (d - 1)` and `¬ DyadicTests.Universal H`. |

### Section 3: `FirstFork` Existence, Triple Ordering, and Window Reduction (**Lean-checked**)

| Theorem | Grade | Statement / Role |
|---|---|---|
| `exists_firstFork` | Lean-checked | Under `Frame q d` and `H : Leveled`, `∃! z₀, FirstFork q d z₀`. |
| `triple_break_ge_firstFork` | Lean-checked | For all `i < d` and `z > 2^(q+(d+d))`, `Triple (2^(q+d+i)) (2^(q+(d+d))) z → z₀ ≤ z` (via `Triple.back_exp`). |
| `triple_precut_ge_firstFork` | Lean-checked | For any pre-cut `r₀ ∈ [2^(q+(d+d)-1), 2^(q+(d+d)))` and `z > 2^(q+(d+d))`, `Triple r₀ (2^(q+(d+d))) z → Triple (2^(q+(d+d)-1)) (2^(q+(d+d))) z ∧ z₀ ≤ z` (via `Triple.back_interval` + `Triple.back_exp`). |
| `bad_at_firstFork_of_split` | Lean-checked | For `4 * d ≤ q`, `z₀ < 2^(q + 8 * d)`, `2 ≤ i < d`: if `Triple (2^(q+d+i)) (2^(q+(d+d))) z₀`, then `∃ x, Low q d z₀ x ∧ BreakAt q d i x`. |
| `window_at_firstFork_pow_iff` | Lean-checked | If `z₀ = 2^(q + n)` (`4 * d ≤ n < 8 * d`, `4 * d ≤ q`), then `Window q d n i` reduces to the single height `z₀`: every bad `Slice q d z₀ x` must have a `Low q d z₀ y` with `Base q d i y` and `y < x`. |

### Section 4: Good-Row Floor Separation and Same-Height Refutation Criterion (**Lean-checked**)

| Theorem | Grade | Statement / Role |
|---|---|---|
| `seed_slice_iff_floor` | Lean-checked | For `2^(q+(d+d)) ≤ z`, `Slice q d z (seed q d) ↔ z = 2^(q+(d+d))`. |
| `good_slice_above_floor_ge` | Lean-checked | For every `z > 2^(q+(d+d))` and every `Slice q d z y` with `Base q d i y`, `seed q d + 2^(2^(q+d+i)+1) ≤ y`. |
| `bad_beats_all_good_same_height_of_lt` | Lean-checked | Above the floor, any `x < seed q d + 2^(2^(q+d+i)+1)` is strictly smaller than every good `Slice q d z y`. |
| `refute_universal_of_low_top_lt` | Lean-checked | If `d + d < n`, `2 ≤ i < d`, `Low q d (2^(q+n)) x`, `¬ Base q d i x`, and `x < seed q d + 2^(2^(q+d+i)+1)`, then `¬ Window q d n i` and `¬ DyadicTests.Universal H`. |

---

## 3. Diagnostic Note from Finite Laver Table Exploration (Hand / Computational Observation)

To test the same-height mechanism behind `refute_universal_of_low_top_lt`, we enumerated `A_9` (table size `2^9 = 512`) in Python for the non-raised toy pin pattern `0 ↦ 0, 1 ↦ 2, 3 ↦ z` (free point `2`, ideal image `4`, seed `2 = 2^2 - 2^1`):
- At `z = 6`: unique `Low` row is `x = 2` (`acts = [0, 2, 4, 6]`, good).
- At `z = 8` (top of the dyadic window `(4, 8]`):
  - `x = 18 = 2 + 2^4` (`g = 2^4 = 16`, `acts = [0, 2, 5, 8]`, **bad**, `Low`).
  - `y = 34 = 2 + 2^5` (`g = 2^5 = 32`, `acts = [0, 2, 4, 8]`, **good**, `Low`).
- Because `18 < 2 + 2^5 = 34`, the bad row `x = 18` sits strictly below the floor-separation threshold `seed + 2^(4+1) = 34` and beats every good row at `z = 8`.
- **Caveat (conjecture / open question)**: In `Raised`, the roof input `2^(q+d)` and the pinned inputs `2^q, 2^(q+1)` are all powers of 2 with `d = 2^k ≥ 4`, `4 * d ≤ n`, and `2^(q+d+i)` is much further from `2^(q+n)` than `4` is from `8`. Determining whether a bad `Low` row below `seed + 2^(2^(q+2d-1)+1)` (or a split triple `Triple (2^(q+d+i)) g t` above `MaxGood`) can actually occur in `Raised` is the sharpest next question for settling `WITNESSES (F)`.

---

## 4. Verbatim `#print axioms` Output

Command run:
```sh
/srv/vault/projects/gemini-mcp/bin/lean -j2 /srv/vault/_Inbox/gemini/logic-unity/GeminiWitnessForwardWindow.lean
```

Output (`EXIT=0`):
```text
'LogicUnity.CrossRepo.GeminiWitnessForwardWindow.exists_maxGood' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardWindow.contest_iff_maxGood' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardWindow.window_iff_maxGood' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardWindow.latest_eq_maxGood_of_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardWindow.Range.jump_same_of_triple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardWindow.maxGood_no_good_triple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardWindow.Range.bad_jump_of_triple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardWindow.latest_no_split_triple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardWindow.latest_no_same_triple' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardWindow.contest_no_split_triple_above_maxGood' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardWindow.refute_universal_of_split_above_maxGood' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardWindow.exists_firstFork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardWindow.triple_break_ge_firstFork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardWindow.triple_precut_ge_firstFork' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardWindow.bad_at_firstFork_of_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardWindow.window_at_firstFork_pow_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardWindow.seed_slice_iff_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardWindow.good_slice_above_floor_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardWindow.bad_beats_all_good_same_height_of_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'LogicUnity.CrossRepo.GeminiWitnessForwardWindow.refute_universal_of_low_top_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
