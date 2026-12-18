# A = C: campaign plan (Claude main thread, 2026-12-18)

Target: `canonicalAnswer 2 = coreBound` in Lean. This is a multi-round campaign. The route is Carlson's order reduction with Wilken's
arithmetic for μ, carried natively. Each link below is a self-contained Lean deliverable; do them in order, one claim per link.

## Where things stand [Lean]

- Pure R₂: translation at every ≤₁-minimal point is a global isomorphism on positive offsets (`RnCarlsonRecurrence.min1_shift_iff`); the κ and
  wall recurrences (`RnKappaRecursion`); ν-blocks and μ (`RnCarlsonRow2Recurrence`).
- Order reduction on every ν-block of every epsilon index: `DotWilkenHeightOrderReduction.chart_order_reduction`. A block of the component of
  κ_α is an initial part of Carlson's relative structure `rel1 α`, `rel2 α` under `liftChart`.
- Exact criterion: `answer_eq_iff_bounded_terminal_caps` (A = C iff the lowered walls are bounded below A on bounded sets of indices), and the
  chain form `AnswerCoreChainFixed` (A-R1567).
- Relative structure: laws (`DotWilkenHeightRelativeLaws`), translation at divisible relative hard walls (`relative_grid_restart`), relative
  roots and indices, the first cycles up to η = α·ω (caps below α·(η+2)).

## What the remaining proof needs, and why

A wall is the lift of a relative wall of R^α; a relative wall at a relative epsilon index is again a lift from a larger base. So the pure theory
has to be redone for `rel1 ρ`, `rel2 ρ`, uniformly in ρ. Heuristic picture, from the checked data (isolated points below α², first reach at α²
of one cell, limit L = α²·ω with reach α+1): the reach of a relative minimum is the relative wall of an earlier point, as in the pure case, and
the first long relative component of R^α sits at the next epsilon number α⁺ above α. Below α⁺ every relative component is short, so caps are
about α·(η+1); a relative row-two pair, hence a pure 3-chain, needs the chart to reach α⁺·(ω+1).

## Links

1. **DONE (A-R1568, `RelativeMinShift.min1_shift`).** **Relative translation at relative minima.** For 0 < ρ, ρ ∣ d, d relative ≤₁-minimal: for all 0 < a and all b,
   `rel_k ρ (d+a) (d+b) ↔ rel_k ρ a b`. Dot's `relative_grid_restart` is the case of a hard wall and includes a = 0. Started in
   `RelativeMinShift` (`rel2_eq_of_min1`, `min1_pad_cover`). Left: tail agreement for positive offsets, the pull and upward transports with the
   base point handled through its reach, and the induction on b.
2. **Relative length law.** The reach of a relative minimum d is d + (a relative wall); the relative κ and wall recurrences.
3. **The relative structure below α⁺.** All components short; closed form for relative walls; hence `terminalCap α η < α·(η+2)` whenever the
   chart stays below α⁺. Consequence: every epsilon index whose μ is below the next epsilon number has its wall below the next epsilon number,
   and κ fixes every epsilon index up to the first one whose chart reaches α⁺.
4. **The first relative pair** at α⁺·ω, α⁺·(ω+1) (relative form of the first-pair theorem), and the relative-to-relative order reduction.
5. **μ at the first level.** A native recursion for μ_α while all earlier charts stay below the next epsilon number (Wilken's μ on that range).
   With 3 and 4: the first 3-chain component is a fixed point of κ (`chain_index_fixed` at n = 0), and its wall is bounded.
6. **Induction on the chain length**: links 3–5 relative to a base, giving `answer_eq_coreBound_of_chain_closed`.

Links 3–6 are sketched, not verified; adjust them when link 2 shows the exact relative recurrences.

## Who holds what (2026-12-18 01:15 CST; the claim files are authoritative)

| Link | Holder | Claim file in `_Inbox/gemini/logic-unity/claims/` |
|---|---|---|
| 1 translation at relative minima | done, A-R1568 | — |
| 2 relative κ and wall recurrences | done, A-R1575 (`RelativeKappaWallRecurrence`, Gemini lane) | — |
| 3 relative structure below the next epsilon | done, A-R1576 (`RelativeBelowEpsilon`, `RelativeBelowEpsilonCaps`) | — |
| 4a first relative row-two pair | done, A-R1577 (`DotRelativeFirstPairResolved.firstPair_nextEps`, Dot) | — |
| 4b relative-to-relative order reduction | partial, A-R1579 (skeleton + chart + first-row expand); released, open | — |
| 5 μ at the first level, first 3-chain component | done, A-R1578 (`NativeMuFirstLevelFinal`): κ(α₁) = α₁, `chainValue 3 = α₁⁺·(ω+1)` | — |
| 6 induction on the chain length | Dot, in progress (modules in the inbox, not filed until the claim is DONE) | `2026-12-18-0146-dot-link6-relative-triple-wall.md` |

After link 3 the open step for n = 1 is: a proper relative pair in a chart of α (a pure 3-chain hosted at α) forces μ_α to reach the
next epsilon number α⁺. With `kappa_fixed_of_charts_below_nextEps` this makes the first 3-chain component a fixed point of κ once link 4a
gives the pair at α⁺·ω, α⁺·(ω+1). The cap bound α·(η+2) of the sketch is false in general (`reach_beyond_two_cells`); only "below α⁺" holds.

Step "is the first 3-chain component the first index with ω^(α·ω) < μ_α" is settled: no, it lies strictly above
(`AnswerCoreFirstChainThreshold.firstChartBeyondCycle_lt_nativeChainIndex_one`, A-R1571).

## State after the first level (2026-12-18 01:45 CST)

The case n = 0 of `AnswerCoreChainFixed.chain_index_fixed` is proved: the index α₁ of the component of the first 3-chain is a fixed point of κ
(`kappa_nativeChainIndex_one_fixed`), μ(α₁) = α₁⁺ and `chainValue 3 = α₁⁺·(ω+1)`. What A = C still needs is the same for every chain length:

- **Link 6.** For n ≥ 1: `nativeChainIndex (n+1)` bounds the walls of all earlier components. The first-level proof used: (a) the relative
  structure below the first relative pair (links 2–4a), (b) pure order reduction, (c) the wall bound from μ. One level up, a pure 4-chain is a
  relative 3-chain in a terminal chart (`terminal_data_for_native_chain`), so (a) has to be redone inside a long relative component: that is
  the relative-to-relative order reduction (link 4b, in progress) followed by the first-level argument relative to the base.
- A uniform statement to aim for: for every base ρ and every k, the least relative k-chain of `rel2 ρ` and the root and reach of its
  component, by induction on k, with the pure case as ρ = 1. Decide this formulation once link 4b reports.

## Link 4b after A-R1579 (2026-12-18 02:20 CST): what is left, in order

1. **Witnesses for the relative minima.** `RelWitness ρ (relKappa ρ r)` for every r below the chart base. Successor indices follow from
   link 2's wall witnesses; limit indices need Carlson Part I §6 (incompressible sets, Lemma 6.6 Claim 1). This is the one missing input of
   the first-row project transport.
2. **First row, project direction**, copying Dot's `project_native_cover` / `native_pull_projects` with the pulled source map.
3. **Second row**, both transports; tools `RelativeRowTwoMSL.na_pad_cover`, `pull_cofinal`.
4. **The induction** of Dot's `chart_order_reduction`, then the check at ρ = 1.

## State after A-R1590 (2026-12-18 13:45 CST)

**The epsilon-by-epsilon climb is not needed for witnesses.** `RelativeWallWitness.recData_of_bounded`: at every index ξ such that
each exceptional index i = ρ·ω^i ≤ ξ has bounded reach, the ξ-th relative minimum exists, its wall is witnessed, and the recurrence
holds. `wallSupply_of_bounded` gives link 4b its `WallSupply` under the same condition. Link 4b itself is done in both rows
(Dot, A-R1580) relative to `ChartHyp` and `WallSupply`.

Open, in order of use:
1. **`ChartHyp ρ α` at every α with bounded exceptional reaches.** Its fields: small intervals (Carlson Theorem 8.1), divisibility of
   κ, `dvd1`. A-R1579's `smallIntervals_of_witnesses` derives the small intervals from witnessed points cofinal below κ; A-R1590
   supplies them. Then the order reduction is free of side hypotheses below the relative core bound.
2. **The relative first level at every base** (link 5 was proved for the pure rows): with 4b, redo `NativeMuFirstLevel` for
   `rel1 ρ`, `rel2 ρ`: the least relative index whose component holds a relative 3-chain is a fixed point of κ^ρ.
3. **Link 6, the induction on the chain length.** Needs a closure statement: for β below the index α of the first (n+3)-chain, the
   first relative (n+2)-chain over the base β lies below α. Not proved for any n ≥ 1.
4. Bounded reach at the exceptional indices is the definition of the domain, not a target.

## State 2026-12-18 15:50 CST (after A-R1593, A-R1594)

Items 1 and 2 of the list above are done by the Gemini lane (A-R1593): `ChartHyp`, block laws and the order reduction at every
exceptional index with bounded exceptional reaches, and the first level for the relative rows. Dot's open round on link 6
(claim `2026-12-18-1429-dot-link6-relativization-closure`) has the exact chain recursion across bases and the first relative
3-chain level at every base without side hypotheses (A-R1594 is a snapshot). **The one open step of A = C is the bound across
bases**; Dot's reduced form: `chainValue (d+2) ≤ nativeChainIndex (d+1)` for unboundedly many d.

## A-R1600 (2026-12-18 15:54 CST): successor-type exceptional indices are short

`RelativeEdgeStops.edge_stops`, `mu_le_omega`, `wall_lt_nextEps`: an exceptional index that is not a limit of exceptional indices has
μ ≤ ω and, when its minimum is below the next epsilon number, its wall is below it too. The exact wall at the second relative epsilon
is e·(ω+1). So chain hosts beyond the first pair are limits of exceptional indices. The transfer to the pure rows is done (`RelativeEdgeStopsPure`): `lhVal α₁⁺ < α₁⁺⁺` and
**`chainValue 3 < nativeChainIndex 2`**, the case d = 1 of Dot's reduced form. Open: d ≥ 2.

## Demoted (2026-12-18 16:07 CST, user decision)

A = C has no component that needs it. It is behind C = W in `ROADMAP.md` and is not a main line any more. The Claude main thread
starts no further A = C rounds. Open rounds of other lanes may finish (Dot's claim `2026-12-18-1429` on the bound across bases).
The route now preferred: `C = W` together with `WILKEN-BRIDGE` (native μ = Wilken's μ), from which A = C follows by
`DotAnswerCoreWall.answer_eq_of_principal_min1_map`. This file stays as the record of links 1–6.

## Coordination

HEIGHT (C = W) is worked by another lane on the same chain family (`HeightRichChainUpper`, `HeightStopsUniformLower`, inbox 2026-12-18). Their
open case is the upper bound for `chainValue 3`; links 3–5 are what it needs too. Post one claim per link.
