# Relative order reduction (A = C, second half of link 4): report

Opus 5.5 subagent for the Claude main thread, 2026-12-18 (01:13–02:15 CST).
Claim: `_Inbox/gemini/logic-unity/claims/2026-12-18-0112-opus-relative-order-reduction.md`.
All modules build with `lanes/main/lb.sh`; no `sorry`, no `native_decide`, no new axioms; every
`#print axioms` line reads `[propext, Classical.choice, Quot.sound]`.

## Summary

Deliverable (1), the relative row-two skeleton, is done uniformly in `ρ`, with Carlson's §8
(Lemmas 8.3–8.7, Theorem 8.8) for `rel1 ρ`, `rel2 ρ`. Its inputs are reduced to Carlson's
Theorem 8.1, and Theorem 8.1 is proved from one input: witnessed points cofinal below `κ`.
Two general laws were proved along the way: the relative Main Structural Lemma (§4) at every
divisible base, and Lemma 3.7.2 (`≤₂` respects `≤₁`). At the first relative epsilon index the
witnesses come from link 2, so the skeleton holds there with only two standing hypotheses:
bounded reach, and `κ + κ ≤ L`.

Deliverable (2) is partly done. The relative chart and its adjunction are proved, and so is one of the four transports
of the first-row reduction: `chart_first_expand` (source `rel1 α` gives target `rel1 ρ`, given agreement below `b`).
The reverse transport and the second row are not done (see "Next step").

## Files (all new, `lean/LogicUnity/CrossRepo/`)

| module | lines | content |
|---|---|---|
| `RelativeRowTwoLaws` | 207 | Carlson §3 for `rel2 ρ`: respect, limit closure, `max₂`, Lemma 3.6.1, `≤₂`-roots |
| `RelativeRowTwoMSL` | 790 | Main Structural Lemma, relative, divisible base, bounded and global forms |
| `RelativeRowTwoSkeleton` | 957 | §8 skeleton: `RelNuSet`, `relNuVal`, `relMuVal`, `relLh2`, `relBlockJ`, Lemmas 8.4–8.7, Thm 8.8 |
| `RelativeRowTwoReach` | 259 | Lemma 8.3 from Theorem 8.1; `blockLaws_of_smallIntervals` |
| `RelativeRowTwoSmallIntervals` | 262 | Theorem 8.1 from cofinal witnesses; `blockLaws_of_witnesses` |
| `RelativeRowTwoFirstEpsilon` | 62 | instance at the first relative epsilon index, using link 2 |
| `RelativeOrderReductionChart` | 250 | relative chart `rchart`, lower adjoint `rlow`, component index `ridx`, adjunction |
| `RelativeOrderReductionExpand` | 487 | first row, expand direction of the order reduction |

## Statements proved [Lean]

Throughout `0 < ρ`; `rel1 ρ`, `rel2 ρ` are Carlson's relative rows (`DotAnswerCoreWallRelative`).

**General laws (`RelativeRowTwoLaws`, `RelativeRowTwoMSL`).**
- `rel2_respects`: `a ≤ b → rel2 ρ a c → rel1 ρ b c → rel2 ρ a b` (Lemma 3.7.2).
- `rel2_limit`, `relLh2_isGreatest(_of_rel1)`: the `≤₂`-reach is closed and `max₂` (`relLh2`) exists when bounded.
- `rel2_strict_incoming` (3.6.1), `rel2Root`/`rel2Root_min2`, `no_rel2_into_reach_of_min2`.
- `RelativeRowTwoMSL.na_shiftB`: if `ρ ∣ d` and `NoAcrossB ρ d c` (no `rel2` edge from `[0,d]` into `(d, d+c)`), then for
  `0 < a ≤ b ≤ c`, `rel_k ρ (d+a) (d+b) ↔ rel_k ρ a b` (k = 1, 2). `na_shift` is the global form. Link 1's `min1_shift` is
  the case of a relative minimum (`noAcross_of_min1`). The proof is link 1's, patched in three places (base point; padding
  via Lemmas 3.9/3.10, `na_pad_cover`). Dot's later `DotRelativeNoCrossShift.first_shift_under_diag` is a first-row
  special case under a stronger hypothesis (no strict `rel2` edge at all below `d + b`).

**Skeleton (`RelativeRowTwoSkeleton`)**, for any `RelBlockLaws ρ κ L` (κ > 0, `ρ ∣ κ`, `Min1 (rel1 ρ) κ`,
`IsLh (rel1 ρ) κ L`, and the three §8 inputs `dvd2`, `dvd1`, `reach`):
- `relNuVal_zero` (`ν₀ = κ`), `relLh2_nuVal_zero` (`max₂ κ = κ`), `relNuVal_isLimit_eq_iSup` (continuity),
  `theta2_eq_muVal_add_one`, `nuVal_le_lh2_le_L`, `lh2_lt_nuVal_succ`.
- `relNuVal_succ_eq_lh2_add_kappa`: `ν_{ξ+1} = max₂(ν_ξ) + κ` (the analogue of `nuVal_succ_eq_lh2_add_kappa`).
- `relLh2_nuVal_succ_eq_self`, `rel2_nuVal_iff_mem_blockJ_dvd` (`ν_ξ ≤₂ δ ↔ δ ∈ J_ξ ∧ κ ∣ δ`),
  `mem_comp_iff_exists_blockJBar` (the `J̄_ξ` partition `[κ, L]`), `noRel2Across_lh2` (8.6.12), `L_lt_lh2_muVal_add_kappa`.
- Lemma 8.7, now unconditional through the MSL: `shift_at_lh2`, `lh2_add_L_eq_L`, `relNuVal_add_succ`
  (`ν_{ξ+1+η} = max₂(ν_ξ) + ν_η`), `relLh2_nuVal_add_succ`.
- Theorem 8.8: `relMuVal_pos` and `relMuVal_addIndecomp` (`0 < μ`, `γ + μ = μ` for `γ < μ`), given `κ + κ ≤ L`.

**Reducing the inputs.**
- `RelativeRowTwoSkeleton.dvd2_of_noAcross`, `dvd1_of_shift`: the divisibility laws from Theorem 8.1 (`RelSmallIntervals ρ κ`).
- `RelativeRowTwoReach.reach_of_small_intervals`: Lemma 8.3 from Theorem 8.1 (with `ρ ∣ κ`, `κ < L`).
  `blockLaws_of_smallIntervals`: `RelBlockLaws ρ κ L` from Theorem 8.1.
- `RelativeRowTwoSmallIntervals.smallIntervals_of_witnesses`: Theorem 8.1 at `κ` from `ρ ∣ κ`, `0 < κ`, `Min1 κ`,
  `rel1 ρ κ (κ+κ)`, and `∀ γ < κ, ∃ w, γ < w < κ ∧ RelWitness ρ w`. `RelWitness` is literally link 2's
  `RelWitnessed` (a finite closed `S` with max `w` that no covering moves below `w`). This replaces Carlson's use of
  incompressible sets (Lemma 6.6) and builds the copies of his Lemma 6.1 from `κ ≤₁ κ+κ` and link 1.
  `blockLaws_of_witnesses` packages it.
- `RelativeRowTwoFirstEpsilon.firstRelEps_blockLaws`: for `AddIndec ρ` and the first relative epsilon index `ε`
  (all `ξ < ε` satisfy link 2's `BelowRelEps`), with `ρ ∣ ε`, `HasRelKappa ρ ε`: if `IsLh (rel1 ρ) κ L` and
  `κ + κ ≤ L` for `κ = relKappa ρ ε`, then `RelBlockLaws ρ κ L`. So the whole skeleton holds for the first long
  relative component, from link 2's `master_below_relEps`.

**Chart (`RelativeOrderReductionChart`, `RelativeOrderReductionExpand`).** `rchart ρ α ν x = ν + κ·(x/α) + κ^ρ_{x%α}`
with `κ = relKappa ρ α` (link 2's enumeration); `rlow ρ α ν (ν+κq+t) = α q + ridx ρ t`, where `ridx ρ t` is the relative
index of the `≤₁`-root of `t` (Dot's `relRoot`).
- `rchart_strictMono`, `rlow_rchart`, `rchart_rlow_le`, `rlow_mono`, `rchart_le_iff` (adjunction `rchart x ≤ z ↔ x ≤ rlow z`
  for `ν ≤ z`), `ridx_relKappa`, `lt_relKappa_of_ridx_lt`, `lex_lt`.
- `chart_first_expand`: with `ChartHyp ρ α` (`0<ρ`, `HasRelKappa ρ α`, `0<α`, `ρ ∣ κ`, Theorem 8.1 at `κ`, `dvd1`), a block
  start `ν` (`BlockStart`: `κ ∣ ν`, `ν` reaches `L`, `Min2 ν`, `ν ≤₂` the multiples of `κ` in `[ν, M]`), `0 < a < b`,
  `rchart b ≤ M`, and `RelBelowAgreement ρ α ν b` (both rows agree under the chart on pairs below `b`):
  `rel1 α a b → rel1 ρ (rchart a) (rchart b)`. The skeleton supplies `BlockStart` for `ν = ν_ξ`, `M = max₂(ν_ξ)`
  (`rel2_nuVal_iff_mem_blockJ_dvd`, `reach`). This is the relative form of Dot's `relative_pull_expands`.

## Hypotheses left standing

1. For the first relative epsilon component: bounded reach of `κ^ρ_ε` and `κ + κ ≤ L` (Carlson's Corollary 7.4,
   relative; only `κ ≤₁ κ + κ` is used).
2. For later epsilon components: witnessed points cofinal below `κ` (link 2 gives them only below the first relative
   epsilon index; beyond it they need the relative incompressible sets of Carlson §6, or an extension of link 2's
   witness recursion).
3. For the order reduction: the reverse transports and the second row (below).

## Corrections to the plan / brief

- Nothing found false. One clarification: the relative skeleton needs no epsilon condition on its own; the only
  place "epsilon above ρ" enters is the existence of witnesses (Theorem 8.1) and `κ ≤₁ κ + κ` (Theorem 8.8).
- `rel_k 1` is the pure structure globally (`DotWilkenHeightPure.carlson_pure`), so the skeleton at `ρ = 1` is the pure
  skeleton; no bridge lemma `RelNuSet 1 = NuSet rows α` was written.

## Next step (precise)

1. **First row, project direction** (`rel1 ρ (l a) (l b) → rel1 α a b` under `RelBelowAgreement`), copying Dot's
   `project_native_cover` / `native_pull_projects`. Define the pulled source map as Dot does,
   `g x = α·slot(f(l(α⌊x/α⌋))) + x % α`: cell bases go to multiples of `κ` because `f` fixes `ν`, `ν ≤₂` every base in
   the block, and `dvd2`; proper `≤₂` edges join bases only, so they transfer with no rigidity. The one missing input
   is **rigidity** `f(δ) + κ_r ≤ f(δ + κ_r)` for cell bases `δ` (Dot's `LocallyRigid` / `residue_witness`). The relative
   route: put `δ + S_r` into the target configuration, where `S_r` witnesses `κ^ρ_r` (`RelWitness ρ (relKappa ρ r)`).
   If `f(δ+κ_r)` leaves the cell the bound is free; otherwise `t ↦ f(δ+t) - f(δ)` is a cover of `S_r` (Theorem 8.1(2)
   both sides, as in `unshift_cover`). So the needed hypothesis is: **every relative minimum `κ^ρ_r`, `r < α`, is
   witnessed**. Link 2 proves witnesses for the walls `max₁(κ^ρ_ξ)` below the first relative epsilon index, not for the
   `κ^ρ_r` themselves. Successor indices follow from walls (`κ_{ξ+1} = max₁(κ_ξ)+1`). Limit indices need Carlson's
   incompressible sets (§6, Lemma 6.6 Claim 1).
2. **Second row**: the pull-with-side clause transfers like `chart_first_expand` (one extra check). The upward clause
   needs relative versions of Dot's `relative_up_expands` / `native_up_projects`. The new
   `RelativeRowTwoMSL.na_pad_cover` (Lemma 3.10 padding) and `pull_cofinal` are the main tools.
3. Then the induction of Dot's `chart_order_reduction`, verbatim, gives the relative-to-relative order reduction.
   At `ρ = 1` it should reduce to Dot's theorem, since `rel_k 1` is pure `R₂` (`carlson_pure`).
