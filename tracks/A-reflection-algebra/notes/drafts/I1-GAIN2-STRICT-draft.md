# I1 gain 2: strictness of the A-R1005 bound, unconditionally (draft)

2026-12-14 · Claude subagent (Lean). Continues A-R1007 / `I1-GAIN2-CALIBRATION-draft.md` §2.
New files only: `lean/LogicUnity/CrossRepo/Gain2Strict{Prefix,,Desc}.lean`, built with
`lake build` of the three modules (4,068 jobs). No `sorry`, no `native_decide` (the concrete
checks are kernel `decide` on 12- and 13-row literal patterns). Every printed axiom list is
`propext, Classical.choice, Quot.sound`.

## Result

**PROVED (Lean): `Gain2Strict.gain_two_gt_D : D S F₀ 0 < BOCutSeries.gain 2`.** So gain 2 is
strictly above D_S(F₀)(0) and A-R1005/A-R1007's lower bound is not exact.

## 1. The general law: prefix monotonicity on complete valid patterns

`Gain2StrictPrefix.prefix_rank_le`: if `Q` is `Valid` and `Stable` (complete: every suitable
row has empty completion in every extension) and `HasRankRaw Q β`, then every prefix `P <+: Q`
with `2 ≤ P.length` has a rank, and that rank is at most `β`. `prefix_rank_mono` is the same
fact for two given ranks. `E_zero_rank_le` is the instance needed here: for a valid, complete,
ranked limit pattern `p`, the index-0 child `E(p,0) = p.dropLast`, which `HasRankRaw.lim` never
ranks, has a rank and that rank is at most `rank p`.

Proof: three lines from existing machinery. `RawStablePrefixAccess.complete_prefix_reached`
says that a ranked complete valid `Q` reaches each of its prefixes `Q.take k` (k ≥ 2) by
literal raw calls. `RawRankBound.bound_on_path` says that raw calls do not raise the rank.

Compared with A-R999's `NormalizedCoverings.prefix_mono`: that lemma needs a class with no
transient (`M`) members. This one allows transient steps and assumes completeness instead.
The rows of the request grammar have transient members, and they are complete.

## 2. The two index-0 children

`Gain2Strict`: `c0.rows` (= `block`'s rows, 13 rows) and `c3.rows` (12 rows) are `Valid` (by
`valid_iff_syntax` + `decide`) and `Stable` (by `stable_of_local` + `decide`).
`c1.rows = c0.rows.dropLast` and `c4.rows = c3.rows.dropLast` hold by `decide`. So
`prefix_rank_le` gives `h0` and `h3` of `Gain2CalibrationChain.gain_two_gt_of_index0`, and
that yields `gain_two_gt_D`.

## 3. Index 0 is harmless everywhere below `block`

`Gain2StrictDesc`: `Step0` admits root moves and limit children of **every** index.

* `moves_good`: literal M calls keep rows valid and complete (`raw_call_valid`, `raw_stable`).
* `desc0_inv`: along `Step0`, from a scoped root term with valid, complete, ranked rows,
  every descendant is scoped, has valid complete rows, and has rank at most the start's.
  Index ≥ 1 children are raw calls. The index-0 child is a prefix, handled by
  `prefix_rank_le`, `Valid.prefix` and `stable_prefix`.
* `ev_desc0_le`: every `Step0`-descendant of `block` has `ev` ≤ gain 2.
* `gain_two_gt_of_desc0`, `chain0`, `gain_two_gt_D'`: a second proof of the strict bound along
  the same 13 steps, with no hypotheses.

So the bounded probe's finding (every overshooting chain uses ≥ 2 index-0 children) is no
longer an obstacle. Future descents below `block` may use any limit index.

## Status

* PROVED: `prefix_rank_le` (complete valid patterns); `E_zero_rank_le`; `h0`, `h3`;
  **D_S(F₀)(0) < gain 2**; `ev_desc0_le` (all limit indices below `block`).
* Not addressed: prefix monotonicity for incomplete patterns (no counterexample sought); the
  exact value of gain 2; how gain 2 compares with BHO (the CONJECTURE of the calibration
  draft is unchanged: on the standard reading, the bound and F₁(0) lie below BHO).
