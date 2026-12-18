# JOINTPINS stage two — report (Opus 5.5 subagent, 2026-12-18)

Target: ROADMAP Active 2, "does stage two exceed stage one?". Deliverable reached: **(c)**, a general closure law with one explicit
hypothesis at `S_E` itself, plus two smaller results that change how the old engine should be read. Neither `S_E = C_E` nor a
strict gap is proved. The `I` side gets an explanation and no new Lean.

All results below are ZFC unless marked "normal measure". Lean: no `sorry`, no `native_decide`, no new axioms. Every listed
theorem has a `#print axioms` line, and each shows only `propext`, `Classical.choice`, `Quot.sound`. Each module was built with
`lanes/main/lb.sh`.

## Files (all new)

| Module | Lines | Content |
|---|---|---|
| `lean/LogicUnity/CrossRepo/JointPinsOpusLowerCut.lean` | 758 | the cut engine without `eqBelowTop`; law (A) |
| `lean/LogicUnity/CrossRepo/JointPinsOpusMovingRow.lean` | 125 | under a normal measure, a pin moves below `S_E`, so `CutLowerData S_E` is false |
| `lean/LogicUnity/CrossRepo/JointPinsOpusLowerCutInstances.lean` | 47 | the old cuts `ω²` and `ε₀` are `LowerCut`s |
| `lean/LogicUnity/CrossRepo/JointPinsOpusRestart.lean` | 544 | restart law (C), pin-free; its tightness; the stand-in must lie below the cut |
| `lean/LogicUnity/CrossRepo/JointPinsOpusRestartEps0.lean` | 93 | `ε₀` is a restart point, so the `< ε₀` threshold is an instance of (C) |
| `lean/LogicUnity/CrossRepo/JointPinsOpusLowerToRestart.lean` | 199 | `LowerCut B → RelCut B`, so (A) implies (C) |

Notation: `S = S_E = (iterCore hreg 1).1`, `C = C_E = coreLimit hreg`, with `hreg : OmegaRegular Ω`; the results hold in any such
well-order, including `Ordinal.{0}`.

## 1. The old cut engine never used its no-move field, and it cannot be instantiated at `S_E` [Lean]

`JointPinsCutPrefixLowering.CutLowerData B` has three fields: `pinnedDownIn`, `eqBelowTop` (no row with roof `< B` moves an
interior pin) and `lowerBelow`. I checked the source: **none of the module's closure theorems uses `eqBelowTop`**
(`E_lower_prefix_of_cut`, `leastTopParam_lt_stageOne_of_cut`, `stageOne_Er_of_cut`, `stageOne_E1_coreLimit_of_cut`). That field
fails as soon as a pin moves below `B`:

- `JointPinsOpusMovingRow.shiftDemand_realizable` (normal measure): the 3-point demand `E 1 (v0,v1) (v1,v2)` is realizable, read
  off a homogeneous chart (`chart_set`, `chart`).
- `exists_moving_row_below_stageOne` (normal measure): some row `E 1 x y` has `x 0 < y 0` and roof `y 1 < S`.
- `not_cutLowerData_of_normalMeasure`, `not_cutLowerData_stageOne` (normal measure): `CutLowerData B` fails for every `B` above
  that roof, and in particular `¬ CutLowerData S`.

`LowerCut B` (`JointPinsOpusLowerCut`) is `CutLowerData B` without `eqBelowTop`. Results:

- `lowerCut_of_cutLowerData : CutLowerData B → LowerCut B`. Also `lowerCut_of_eps0Cut` for the duplicate structure in
  `JointPinsEps0StageOneClosure`, `lowerCut_omega_sq`, `lowerCut_eps0`.
- `E_lower_prefix_of_lowerCut`, `leastTopParam_lt_stageOne_of_lowerCut`, `stageOne_Er_of_lowerCut`,
  `stageOne_E1_coreLimit_of_lowerCut`: the lane's proofs, run on `LowerCut`.
- `lowerCut_le_stageOne : LowerCut B → B ≤ S`.
- **`stageOne_eq_coreLimit_of_lowerCut : LowerCut S → S = C`** (law A). The same with the fields split:
  `stageOne_eq_coreLimit_of_pinnedDownIn_lowerBelow`; contrapositive: `not_lowerBelow_of_gap`.
- `pinnedDownIn_stageOne_of_eq : S = C → (PinnedDown S ↔ PinnedDownIn S)`. So if the target holds, the pinning half of (A) is just
  "every point below `S` is the least coordinate of some positive demand".
- `stageOne_eq_coreLimit_of_pinnedDown_of_eq_coordMinBound : PinnedDown S → S = S_min → S = C`, via the lane's
  `core_of_pinnedDown`.
- `gap_anatomy`: given `PinnedDown S`, a strict gap needs both `S < S_min` and `¬(PinnedDownIn S ∧ LowerBelow S)`.
- `lower_of_lt_head`: lowering a fixed prefix is automatic when the new prefix lies below the old first coordinate. So a failure
  of `LowerBelow` needs an interleaved prefix of length at least 2.
- `JointPinsOpusLowerCutInstances.stageOne_E1_coreLimit_of_lt_eps0`: the `< ε₀` threshold as an instance of the law.

What this changes: the obstruction recorded in the notes (`A-R1584`, memo `…1012-jointpins-eps0-mul-omega`) is "`CutLowerData`
cannot be pushed past `ε₀` because `ε₀` is not `PinnedBelowIn B` for `B ≤ ε₀·ω`". That concerns intermediate cuts. There is no
need to climb through them: the engine can be applied at `B = S` in one step. What it needs there is `PinnedDownIn S` and
`LowerBelow S`. Moving pins below `S` do not touch either.

## 2. The restart law: one hypothesis at `S_E`, no pinning [Lean]

This is the soft argument the brief suggested (the shape of `A-R1590`'s `relWitnessed_wall`). Its pieces:

- **`reflect_below_stageOne`**: every finite set has an order- and row-preserving image below `S`, with nothing fixed. This plays
  the role translation played in `A-R1590`.
- **The stand-in.** One point `w < S`, placed above the parameters, replaces the whole parameter prefix of every row that reaches
  past the cut.
- **A least-top witness** below the stand-in pushes the image above the parameters.

Definitions (`JointPinsOpusRestart`):

- `RelCut D`: every row `E n x y` with `D ≤ y s`, whose coordinates below index `s` are `< D`, fixes those coordinates. Also, for
  every `w < D` above them, `E (n-s+1) (w, x s, …, x n) (w, y s, …, y n)`. In words: the structure above `D` sees what is below `D`
  only through fixed parameters, and does not care which ones.
- `NoCross D`: `x i < D → y i < D`.
- `LimitOfTops D`: least tops are cofinal below `D`, with room above each one.

Theorems:

- **`leastTopParam_lt_stageOne_of_relCut`**: `RelCut D ∧ NoCross D ∧ LimitOfTops D` implies that every demand with parameters below
  `D` has least top `< S`. Pinning is not used.
- `noCross_stageOne`, `limitOfTops_stageOne`: the side conditions hold at `S` unconditionally. They follow from
  `E_lt_stageOne_iff` and `stageOne_not_covBy`.
- **`stageOne_eq_coreLimit_of_relCut : RelCut S → S = C`.** This is the isolated hypothesis.
- `stageOne_eq_coreLimit_of_cofinal_relCut`: restart points that are cofinal below `S` also suffice.
- **Tightness.** `BotRows` is the set of instances of `RelCut S` on the rows `E 1 (⊥, S) (⊥, c)`. We have
  `bot_rows_of_relCut : RelCut S → BotRows` and **`stageOne_eq_coreLimit_iff_bot_rows : S = C ↔ BotRows`**. So on that one family
  of rows the hypothesis is exactly the target.
- `relativize_at_reach_source_fails`: suppose `Reach B c`, `B ⋖ b < c` and `p < B`. Then `E 1 (p,b) (p,c)` holds while
  `E 1 (B,b) (B,c)` fails. So "replace the prefix by the cut point itself" is false at every reach source, and at `S` whenever
  `S = C`. The stand-in has to lie strictly below the cut. (I first tried that version; it is refutable.)
- Coverage. `JointPinsOpusRestartEps0` proves `relCut_eps0`, `noCross_eps0`, `limitOfTops_eps0` and
  `leastTopParam_lt_stageOne_of_lt_eps0`: the `< ε₀` closure follows from the restart law, using the lane's cut raising and
  `lower_of_lt_head`.
- `JointPinsOpusLowerToRestart.relCut_of_lowerCut : LowerCut B → RelCut B`. So **(A) ⇒ (C)**. Of the two sufficient conditions,
  `RelCut S` is the weaker.

The resulting chain at `S`: `LowerCut S` ⇒ `RelCut S` ⇒ `BotRows` ⇔ `S = C`.

## 3. Assessment of the hypothesis `RelCut S_E` [paper]

`RelCut S` can fail in exactly two ways:

1. a row with roof `≥ S` moves a point `a' < S`;
2. a row with roof `≥ S` and fixed parameters `P` is a row over `P` but not over some `w ∈ (P, S)`, because it has to move a point
   between `P` and `S`.

Way 1 is impossible for points that are pinned with a witness below `S`: `eq_of_pinnedBelowIn`. Under `S = C` that covers every
pinned point (`pinnedDownIn_stageOne_of_eq`). Way 2 is excluded by pinning plus prefix lowering below `S`
(`relCut_of_lowerCut`). So `RelCut S` follows from two Carlson-type regularity statements about `E` restricted to `[0, S)`:

- (P) every point below `S` is the least coordinate of a finite positive demand;
- (L) fixed parameter prefixes of rows with roof `< S` can be lowered.

Evidence:

- (P) holds below `ε₀` (`pinnedDown_eps0`) and at `ω·2` and other small landmarks.
- (L) holds below `ε₀` (`cutLowerData_eps0`). The classification on `[0, ε₀·ω)` (`E_succ_lt_eps0_mul_omega_iff`: a row is "prefix
  fixed and some point in `(y k, x (k+1)]` reaches the roof") is visibly monotone under lowering the prefix.
- Neither is touched by moving pins below `S` (§1).
- Neither is known anywhere above `ε₀·ω`.

My belief: `S_E = C_E` is more likely than a gap. The reason is the analogy with Carlson's theorem that every ordinal below the
core of `R_n` lies in an isominimal copy. I found no mechanism for a gap other than a failure of (P) or (L). Neither is computed
past `ε₀·ω`, so this belief is not evidence-backed beyond `ε₀`. **I do not report `S_E = C_E` as a result.** It is conditional on
`RelCut S_E`, which is open.

## 4. The `I` side [paper]

The `E` argument transfers positive information in one direction only. Rows are preserved, and the prefix is lowered or replaced
by a stand-in. Non-rows are never shown to stay non-rows. `I` uses exact copies (facts and non-facts). A mixed list `L ++ g(H)`
in the image must be a non-fact exactly when the original was, and the stand-in trick gives no information about that.

The two-sided analog of `RelCut` on `I` is "no nontrivial fact crosses `D`". The lane already has it as
`ImageCoreNoCrossingCollapse.stageOneI_eq_leastCoreI_of_cofinal_noCrossing`, with the converse desert theorem
`exists_noCrossing_desert_of_stageOneI_lt_leastCoreI`.

One difference matters. On `E` a single restart point at `S_E` itself suffices. On `I` the crossing condition is needed at
points cofinal below `S_I`, because NoCrossing at `S_I` says nothing about lists that lie entirely below `S_I` after copying. I
did not formalize an `I` statement.

## 5. Corrections to the brief and the notes

- **The old engine.** The notes and memos treat the cut engine as stopping where moving pins appear, or where `PinnedBelowIn`
  fails at intermediate cuts. In fact `eqBelowTop` is never used by the closure proofs, and the engine can be applied at `S_E`
  itself (§1). The real requirement there is `PinnedDownIn S_E ∧ LowerBelow S_E`.
- **`CutLowerData S_E` is false** under a normal measure (`not_cutLowerData_stageOne`). Any plan to prove `CutLowerData` at or near
  `S_E` is a dead end.
- **The brief's lead**, "closure from `S_E` being a limit of restart points", works if a restart point is phrased with stand-ins
  strictly below it. The naive version, in which `S_E`, or a cut point that is a reach source, is inserted as the fixed parameter,
  is refutable (`relativize_at_reach_source_fails`). With stand-ins, a restart at `S_E` itself suffices; cofinality is not needed.
- **Width-1 parameter closure.** The lane's `stageOne_eq_coreLimit_iff_forall_E1` (`S = C ↔ ∀ p < S, E 1 (p,S)(p,C)`) can be
  sharpened: one row family at the bottom parameter decides it (`stageOne_eq_coreLimit_iff_bot_rows`).

## 6. Next step

Prove or refute (P) and (L) above `ε₀·ω`. They are general laws, not thresholds. Concretely:

1. **First test of (P): is `ε₀` a least coordinate?** The candidate demand is the width-1 shift row `shiftDemand`. Its least first
   coordinate is `≥ ε₀`, because coordinates below `ε₀` never move (`ordinal_eq_of_x_lt_eps0`). Under a normal measure the demand
   is realizable (`shiftDemand_realizable`). If its least first coordinate is exactly `ε₀`, then `ε₀` is pinned, with a witness
   above `lh(ε₀) ≥ ε₀·ω`.
2. **(L) in general.** Find a proof of prefix lowering that does not go through the `ε₀` classification, or the first row with roof
   `< S_E` where lowering fails. By `lower_of_lt_head` such a row must have an interleaved prefix of length at least 2.
3. If either fails, `gap_anatomy` and `not_lowerBelow_of_gap` say where a gap witness must live.

Not done: the `I` side in Lean; any computation of `E` above `ε₀·ω`.
