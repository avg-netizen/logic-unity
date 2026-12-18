# A = C, link 5: μ at the first level and the first 3-chain component (report)

2026-12-18 01:41 CST · Opus subagent for the Claude main thread. Standard axioms only (every `#print axioms` is
`[propext, Classical.choice, Quot.sound]`), no `sorry`, no `native_decide`. All three modules build with `lanes/main/lb.sh`.

## Files

- `lean/LogicUnity/CrossRepo/NativeMuFirstLevel.lean` (333 lines): hypotheses, the μ-threshold law, `nativeChainIndex 1` as a least
  μ-index, walls below it, κ-fixedness.
- `lean/LogicUnity/CrossRepo/NativeMuFirstLevelChain.lean` (374 lines): ν-bounds from block widths, the first-level wall law,
  μ and the wall at `α₁` exactly, `chainValue 3`.
- `lean/LogicUnity/CrossRepo/NativeMuFirstLevelDischarge.lean` (190 lines): link 3 (`RelativeBelowEpsilon`, in the repo) discharges
  the link-3 hypothesis; the results restated with only link 4 assumed; Dot's remaining `ShortBefore` proved; the HEIGHT reduction.

Notation: `α⁺ = nextEps α` (`HeightStopsTerminalCaps`), `α₁ = nativeChainIndex 1`, all in namespace
`LogicUnity.CrossRepo.NativeMuFirstLevel`.

## Named hypotheses

- `BelowNextRelative α` (link 3): `relativeIndex α α⁺ = α⁺`; relative components starting below `α⁺` stay below `α⁺`; no proper
  `rel2 α` pair starts below `α⁺`. **Discharged for every epsilon α**: `belowNextRelative` (from `relKappa_nextEps`,
  `relKappa_relativeIndex`, `component_lt_nextEps`, `no_rel2_below_nextEps`).
- `FirstRelativePair α` (link 4, Dot): `rel1 α α⁺ (α⁺·(ω+1))`, `rel2 α (α⁺·ω) (α⁺·(ω+1))`, and every proper `rel2 α` pair has
  target `≥ α⁺·(ω+1)`. **Still a hypothesis**, as `PairUpTo α₁` (at the epsilon indices `≤ α₁`). See the next step below.

## Statements proved

Unconditional:
1. `next_le_mu_of_terminal_host'`: a relative row-two pair in the terminal chart of an epsilon index α forces `α⁺ ≤ μ_α`.
2. `nextEps_le_mu_nativeChainIndex_one`: **`α₁⁺ ≤ μ_{α₁}`.**
3. `terminalCap_lt_next_of_mu_lt'`: `μ_α < α⁺` ⇒ the terminal chart stays below `α⁺`.
4. `lhVal_lt_next_of_mu_lt'`: **first-level wall law**: `μ_α < α⁺` and `κ_α < α⁺` ⇒ `lhVal α < α⁺`. It uses
   `nuVal_le_of_width_bound` (`ν_ξ ≤ D·(1+ξ)` when `κ ≤ D` and the earlier block widths are `≤ D`) and Dot's terminal width growth.
5. `shortBefore_nextEps`: Dot's `ShortBefore ρ (nextEps ρ)` for every additively indecomposable ρ. This is the one hypothesis left in
   his inbox theorem `DotRelativeFirstPairExact.firstPair_at_firstEps`.

With link 4 (`PairUpTo α₁`):
6. `terminal_host_of_next_le_mu` (with `FirstLevelRelative α`): `α⁺ ≤ μ_α` ⇒ the lift of `α⁺·ω <₂ α⁺·(ω+1)` lies in the terminal
   block of α. With 1, **an epsilon α hosts a terminal 3-chain iff `α⁺ ≤ μ_α`.**
7. `nativeChainIndex_one_isLeast'`: **`α₁` is the least epsilon `α < A` with `α⁺ ≤ μ_α`.**
8. `lhVal_lt_nativeChainIndex_one`, `kappa_nativeChainIndex_one'`: every component with index below `α₁` has its wall below `α₁`,
   so **`κ(α₁) = α₁`** (`chain_index_fixed` at n = 0).
9. `nativeChainIndex_one_mu'`: **`μ_{α₁} = α₁⁺`**, the terminal chart is exactly `α₁⁺·(ω+1)`, the terminal block starts at `α₁⁺`, and
   `lhVal α₁ = α₁⁺ + α₁⁺·(ω+1)`.
10. `chainValue_three_eq'`: **`chainValue 3 = α₁⁺·(ω+1)`**. The least pure 3-chain is `α₁⁺ <₂ α₁⁺·ω <₂ α₁⁺·(ω+1)`. This agrees with
    the page-21 form of Wilken's BH example (A-R1566), with `α₁` in the role of BH.
11. `chainValue_three_lt_thetaSup_iff`: the HEIGHT lane's open case `chainValue 3 < thetaSup stdΩ 3 0` **is equivalent to
    `α₁⁺ < thetaSup stdΩ 3 0`** (more generally `chainValue_three_lt_eps_iff`, for every epsilon X).

## What was wrong

- The plan's heuristic "the first 3-chain needs μ_α at least about λ^ω" is wrong. The threshold is `μ_α ≥ λ = ω^λ`, and at `α₁` equality
  holds: `μ_{α₁} = α₁⁺`. Reason: by Dot's `terminal_rank_window`, the terminal chart's relative root has index about `α·η` when `μ = ω^η`.
  Since `α·α⁺ = α⁺`, that index reaches `α⁺` exactly when `η ≥ α⁺`.
- Step 1 of A-R1567 was already decided negatively (`AnswerCoreFirstChainThreshold`). The correct identification is item 7.
- Not a correction, but a related remark: the case `μ_{α₁} = ω^(α₁⁺+1)` is excluded by a block argument. If `ω^{α₁⁺}` were a non-terminal block, its
  cap would be a successor grid point at or above `α₁⁺·(ω+1)`, hence strictly above it (`α₁⁺·(ω+1)` is a limit). That block would then hold a
  3-chain below `chainValue 3`.

## Not done

- **Deliverable 1 only in part.** The threshold law (items 1, 6) and the wall law (item 4) are two-sided μ-information at the first level, but
  there is no native recursion computing `μ_α` from earlier components. There is also no identification with Wilken's `muOp`. A lower bound on μ
  at some explicit index is what an upper bound on `α₁` (hence HEIGHT item 11) needs.
- `chainValue 3 < thetaSup stdΩ 3 0` itself: reduced to `α₁⁺ < thetaSup stdΩ 3 0` (item 11). This is a comparison of the native index `α₁`
  with Wilken's tower, and it is not proved here.

## Precise next step

1. **Close link 4 in the repo** (this makes items 6–11 unconditional). File Dot's inbox modules (`DotRelativeNoCrossShift`,
   `DotRelativeFirstPair*`). Then apply `firstPair_at_firstEps` with `F : FirstEpsOver α (nextEps α)` (fields from `addIndec_of_eps`,
   `basePow := ⟨α, ep.symm⟩`, `nextEps_le_of_lt_eps`) and `short := shortBefore_nextEps (addIndec_of_eps ep)`. Feed the result to
   `firstRelativePair_of_dot`, which also needs the rail `rel1 α α⁺ (α⁺·ω)`. That rail is `dS` inside Dot's proof and is not exported; export it
   (one line: `firstRow_rail_of_two … 1`). Note: by itself, Dot's statement does not give `reach_top`, because the relative root of
   `α⁺·(ω+1)` is only known to lie in `[α⁺, α⁺·ω)`.
2. **The n = 2 step (link 6).** The same argument one level up needs the relative version of items 1–9: the relative μ of the relative
   component at `α₁⁺` inside `rel α`, and the relative pair at the next epsilon above it. The existing `RelativeMinShift`,
   `RelativeKappaWallRecurrence` and the relative order reduction claimed at 01:12 are the inputs.
