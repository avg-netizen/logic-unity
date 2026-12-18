# A = C, link 3 — the relative structure below the next epsilon number (report)

2026-12-18 01:32 CST · Opus subagent for the Claude main thread. Standard axioms only (every `#print axioms` is
`[propext, Classical.choice, Quot.sound]`), no `sorry`, no `native_decide`. Both modules build with `lanes/main/lb.sh`.

## Files

- `lean/LogicUnity/CrossRepo/RelativeBelowEpsilon.lean` (327 lines): the relative part.
- `lean/LogicUnity/CrossRepo/RelativeBelowEpsilonCaps.lean` (146 lines): the pure consequences through Dot's charts.
- `lean/LogicUnity/CrossRepo/RelativeKappaWallRecurrence.lean`: **link 2, copied unchanged** from
  `_Inbox/gemini/logic-unity/2026-12-18-RelativeKappaWallRecurrence.lean` (claim 0042, status DONE). It builds in the repo
  (`lb.sh`: 4061 jobs, 0 errors, standard axioms). Link 2 is **imported, not assumed**: no hypothesis structure stands in for it.

## Statements proved

`NextEps ρ l` := `ρ < l ∧ ω^l = l ∧ ∀ γ, ρ < γ → γ < l → ω^γ ≠ γ` (l is the least epsilon number above ρ); `exists_nextEps`,
`nextEps_le`, `nextEps_unique`. Below, `ρ` is additively indecomposable (`AddIndec ρ`), `κ^ρ_i = relKappa ρ i`,
`lh = relLh ρ` (link 2).

Relative (`RelativeBelowEpsilon`):
1. `belowRelEps_of_lt_nextEps`: every `i < l` satisfies link 2's `BelowRelEps ρ i`, so `master_below_relEps` (relative κ,
   bounded reach, Cor. 7.3 recurrence) covers all of `[0, l)`.
2. `short_below_nextEps`: for `i < l`, `lh(κ^ρ_i) = κ^ρ_i` or `lh(κ^ρ_i) < κ^ρ_i + κ^ρ_i`. (Non-multiples of ρ and successor
   multiples are single points; at `i = ρ·(q₀+ω^β)` the recurrence gives `κ_i + lh(κ_β)` with `β < i`, and `lh(κ_β) < κ_{β+1} ≤ κ_i`.)
3. `bounds_below_nextEps`: for `i < l`, `κ^ρ_i ≤ ρ·ω^i` and `lh(κ^ρ_i) < ρ·ω^(i+1)`; `relLh_lt_nextEps`: `lh(κ^ρ_i) < l`.
4. `relKappa_nextEps`: `κ^ρ_l = l`.
5. `min1_short_below_nextEps`, `component_lt_nextEps`: every relative minimum `c < l` has bounded reach, short, below `l`;
   `rel1 ρ x y` with `x < l` forces `y < l`.
6. `least_pair_root_long` (**general, every `0 < ρ`**): if `z` is the least target of a proper `rel2 ρ` pair, its root `c`
   satisfies `c + c ≤ z` (proof: translation by link 1's `min1_shift`).
7. `no_rel2_below_nextEps`: every proper `rel2 ρ a b` (a < b) has `l ≤ a`. This is stronger than "no target below l".
8. `reach_beyond_two_cells`: for `1 < ρ`, `q = ω^(ρ·ω)`: `κ^ρ_{ρ·q} = ρ·q` and `lh = ρ·q + ρ·ω + 1 > ρ·(q+2)`.

Pure (`RelativeBelowEpsilonCaps`), for an epsilon `α < A`, `ω^η = μ_α`, `NextEps α l`:
9. `relative_position_lt`: a position whose relative root has index `< j` (`j < l`) is below `α·ω^j`.
10. `terminalCap_lt_of_mu_lt_nextEps`: if `μ_α < l` then `terminalCap rows α η < α·ω^(α·(η+1)) < l`
    (with Dot's `terminal_rank_window`).
11. `wall_lt_eps_of_mu_lt_nextEps`: if `μ_α < l` then `lhVal α < l'` for every epsilon `l' > κ_α`. So the wall is below the next
    epsilon number above `κ_α` (with Dot's `wall_lt_caps_multiplier`).
12. `kappa_fixed_of_charts_below_nextEps`: if every epsilon `β < α` has `μ_β` below the least epsilon number above `β`, then
    `κ_α = α`. This extends Dot's `first_self_exceeding_kappa_fixed` (`μ_β ≤ β`) and covers the first index whose chart reaches its
    next epsilon number. In the proof, at most one epsilon `β₀ ≤ s` has its next epsilon number above `s`, so one cap bound `M < α` serves all of them.

## What was wrong or changed

- **"Everything below α² isolated" is false relatively.** Link 2 gives `κ^α_{α·ω} = α·ω` reaching `α·ω+1`, and Dot's
  `relative_cycle_limit_cell` already allowed such reaches `α·η + r`. The useful true statement is "short" (item 2).
- **The bound `terminalCap < α·(η+2)` does not follow from the relative structure for all η < l.** Item 8: the component with index
  `α·q` (`q = ω^(α·ω)`) reaches `α·q + α·ω + 1`. Whether a terminal chart realises this was not decided. The bound that holds
  uniformly is item 10. It is enough for all the stated consequences, because only "`< l`" is used.
- The sketch's `κ^ρ_i ≤ H(i)`, `max₁(κ^ρ_i) < H(i+1)` with `H(i) = ρ·ω^i` is correct as stated (item 3). `κ^ρ_λ = λ` is correct (item 4).

## Next step

Link 4/5 consumer: show that a proper relative pair in a chart of α (equivalently a pure row-two 3-chain hosted at α) forces
`μ_α ≥ α⁺`, by combining item 7 with `chart_order_reduction`. This needs a bound on every chart position, not only the terminal cap.
With item 12 it would give: the least 3-chain index α₁ is at least the first epsilon α with `μ_α ≥ α⁺`, and that index is κ-fixed.
Then A-R1567 n = 1 reduces to "the first such α hosts the pair λ·ω, λ·(ω+1)" (link 4 and Dot's `pair_in_positive_chart_iff`).
