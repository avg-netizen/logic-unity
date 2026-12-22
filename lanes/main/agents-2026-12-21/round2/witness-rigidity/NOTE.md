# WITNESSES, forward half — not settled; a least roof cannot be split by transport, and on `middle` the replies are the third points of four-point orbits

21 December 2026 · Claude lane (Fable 5.2), round 2 · [Lean] Components 2, 3, 6 · WITNESSES · **target not settled: two laws, an exact reformulation for `middle`, the residual**

Module: [RoadWitnessRigid](../../../../../lean/LogicUnity/CrossRepo/RoadWitnessRigid.lean), namespace `LogicUnity.CrossRepo.RoadWitnessRigid`. Table vocabulary throughout (`sigN N w`, `actN N w`, residues `evalL n w`); no `Leveled`, no chart or tape object.

The target changed during the round, and a second round on the new target followed. Part 0 is the second round. Part 1 is the forward question (does the solver's reply stay pointwise minimal over a minimal chart). Part 2 records what was done on the first target (rigidity), now superseded by A-R2391.

## 0. Second round on the forward half (evening) — still not settled; the obstruction on `middle`

Target of this round: settle (R1)/(R2) below on `middle`, now that the stem has the least chart `[0,1,2,4,256]` ([Lean] `chart_all`, `stem_least` in the desk note `_Inbox/gemini/claude/logic-unity-claude-desk-2026-12-21-b/`, plus Dougherty's value j(7)(κ₂) = γ₂₅₆ [source]). **Neither (R1) nor a smaller feasible reply was obtained.** Nothing in the module depends on the value 256 or on the inbox modules: every statement holds for an arbitrary `t`.

Added [Lean]:

- `middle_replies` (with `row_five`). At a chart `[0,1,2,4,t,p]`, with the generator orbit `0 ↦ 1 ↦ 2 ↦ 4` at height `N` as explicit hypotheses: `(∃ u, Row N u [0,1,4,t,p] 2 ∧ actN N u 2 = r) ↔ ∃ g, sigN N g = 4 ∧ g: 4 ↦ t ↦ r ↦ p`. This is item 3 below in the `Row` vocabulary of the solver.
- `square_orbit`. A word `h: y ↦ z ↦ t` has a square `h·h` first moving `z` with orbit `z, t, h(t), h(h(t))`. So every triple word `2 ↦ 4 ↦ 256` gives a feasible reply `h(256)` at the roof `h(h(256))`.
- `transport_third`. If `x` fixes everything up to `t` and `g` has orbit `z, t, r, p`, then `x·g` has orbit `z, t, x(r), x(p)`, and `x(r) ≠ r` forces `p < x(p)`. So at the least end no two orbits with different third points are transports of one another. With `cross` (item 4), a second third point `r' > r` at the least end must come from a word that is not `x·g` and comes with a word `t ↦ r' ↦ q`, `q < p`.

Why it is not settled [hand]:

- (R1) is the anchor-4 form of what the desk notes proved at anchor 2: there, the triples `2 ↦ z ↦ t` with `z ≥ 4` have least end 256, attained only at `z = 4` (`two_wide`). The lower side came from square bounds. The upper side came from one explicit value in the literature. For the orbits `4 ↦ 256 ↦ r ↦ p` neither side is available.
- Upper side. The only orbit words I can write down are squares of triple words and their transports. With `w` the row-three word (`0 ↦ 2, 1 ↦ 4, 2 ↦ 256`) and `h = w·1`, `h·h` has third point `w(4)` and end `w(1(4))`, above the fourth generator iterate. The square of the eighth power gives `7(4)` and `7(1(4))` (writing `7` for the seventh power), again above the fourth generator iterate. Nothing says these ends are least, and at anchor 2 the analogous orbit of the generator was not least (`eighth`).
- Lower side. The square bounds are lower bounds for single images. They do not compare two candidates for `p`, and they do not bound `r` in terms of `p`.
- So the least end `p` is unknown, and no argument here distinguishes the words that reach it. A proof of (R1) needs either the exact value of the least end of an orbit `4, 256, ·, p` with a word attaining it (as Dougherty's value did at anchor 2), or a law that the third point is determined by the first two points and the end. The second is false without the word "least" (A-R2391, Part 2 below), and `transport_third` shows the known counterexamples all raise the end.
- (R2) is not reachable either: `bit_clear` compares residues at the height of the third point, the solver at the height of the end.

For a general active row nothing can be said beyond Part 1: `middle` did not fall.

## 1. Forward half

### Proved [Lean]

1. **A least roof cannot be split by transport** (`no_split`, `split_agree`). Let `c·D` send the pins `pairs` and `b ↦ p` with `p < N`, let `c` fix every pin and `b`, and suppose no word sending the pins has `b ↦ r` for any `r < p`. Then `D` already sends the pins and `b ↦ p`, `p < sigN N c`, and `c·D` agrees with `D` at every level `≤ b`. So any two transports `c·D`, `c'·D` that keep such a row agree on all its requests. The splittings of A-R2391 (`h·f` against `(h·h)·f`) are of this form, so they need a roof that is not least for its pins.
2. **An attained value is a zero bit of the residue** (`bit_clear`, `upper_skips`). If `w` sends some `k < m` to `m` (with `m < N`), then `evalL (m+1) w < 2^m`. A residue in the upper half at bit `s` takes no value `s`. The solver compares residues at height roof + 1; this is the only link between that order and the replies proved here.
3. **On a row over the generator orbit, replies are third points of orbits** (`reply_iff_orbit`, with `orbit_of_row`, `row_of_orbit`, `pred_word`, `succ_residue`, `same_residue`). Let the generator have orbit `0, x, y, z` at height `N ≥ 1`, `z ≥ 1`. Then
   `∃ u, sigN N u = 0 ∧ u: 0 ↦ z, x ↦ t, y ↦ r, z ↦ p`  ⟺  `∃ g, sigN N g = z ∧ g: z ↦ t ↦ r ↦ p`,
   by `g = u·1`, and the residue of `g` is the residue of `u` plus one, so the least row word is the predecessor of the least orbit word.
   For `middle` (row `[c,x,z,t,p]` of stride two, request `y`) this says: the feasible replies at a chart with `c,x,y,z` on the generator orbit are exactly the third points of words first moving `z` with a four-point orbit `z, t, ·, p`, and the solver's reply is the third point of the least such residue at height `p+1` (that the solver takes the least residue is read from [WITNESSES-MIDDLE.md](../../../full-i1-2026-12-20/WITNESSES-MIDDLE.md), not re-proved here).
4. **Two third points give a shorter triple** (`cross`). If `g: z ↦ t ↦ r` and `g': z ↦ t ↦ r' ↦ p` with `t < r < r'` and `p < N`, then `g'·g` first moves `t`, sends `t ↦ r'`, and sends `r'` strictly between `r'` and `p`. So a failure of the forward test on `middle` (solver's reply `r'`, a smaller feasible `r`) forces a word `t ↦ r' ↦ q` with `r' < q < p`.

### Not proved

**The forward half is open in both directions.** No minimal chart with a strictly smaller feasible reply was found, and no proof that none exists.

### Why it stopped here

- Item 1 removes the only known source of two replies, but only where the roof is least for the pins and the transporting word fixes every pin. Neither holds in general on a minimal chart. In a valid tape every row ends with two consecutive points, so the last pin of the second block is the previous row's roof: it is fixed by another row, not least for this row. On `middle` the row asks `x ↦ t` with `t = τ ≥ 256`, while the least image of `x` under a word `c ↦ z` is `z+1`. A transport that produces such a row must move pins, and `no_split` does not apply.
- [computation, the main thread's `rowsweep.c` at cap 11, rerun once] On rows where witnesses disagree and everything is visible (all have the extra level between two pins of the first block), the least residue gives a non-least image in 19 of 20 cases (stride two: 11 of 12; stride three: 8 of 8). In the two cases decoded by hand (47 against 207 on `[0,2,4,8]`, 79 against 143 on `[0,3,4,8]`) the least residue is the transport of the translation 15 by the word of lower critical level, which moves more. So "least residue ⇒ least reply" is false as a law of rows; the forward half can hold only if the witnesses of an active row at a minimal chart agree outright, or for a reason special to those rows.
- A converse of item 2 would turn a set bit into a transport and reduce everything to item 1. It is false beyond one level: at height 7 the residue 13 = 8 + 5 has bit 3 set and is not `c·D` for any `c` of level 3 (the row of 8 is 9, 10, 11, 12, 109, …). A set bit `m` is a transport only modulo `2^(m+1)`.
- Nothing here can be evaluated. No completion step on a valid tape of at most six rows has an admitted chart with all entries ≤ 16 (main thread's note), charts of Mixed tapes need a level ≥ 256 (MIXED-MINIMA item 5), and the family of Part 2 needs a four-point orbit with a level strictly inside its first step, which no table computed so far shows.

### Residual, as statements

On `middle` with `c,x,y,z` on the generator orbit, `t = τ`, and `p` the least end of a four-point orbit `z, t, ·, p` of a word first moving `z` (by item 3):

- **(R1)** All such orbits have the same third point. This gives the forward half on that chart. Falsifier: two orbits `z,t,r,p` and `z,t,r',p` with `r < r'`; by item 4 it comes with a word `t ↦ r' ↦ q`, `q < p`.
- **(R2)** If R1 fails: the least residue with such an orbit has the least third point. By item 2 a residue with third point `r` has bit `r` clear and one with third point `r' > r` and the same lower bits has bit `r` set, which decides the order only at height `r+1`, not at height `p+1`.

For a general active row the same two questions are posed for the words on its pins, with the roof and the second-block pins fixed by the rest of the chart rather than least.

The related question of the MIXED-MINIMA lane (does a triple from 2 through `z ≥ 5` end below τ) is not decided by any of this.

## 2. First target (rigidity, agreement on requests) — refuted; superseded by A-R2391

[hand; not built in this lane] For any word `g` with `x₀ = crit g`, `xᵢ₊₁ = g(xᵢ)`, put `D = (g·g)·g`, `far = (D·(g·g))·D`, `near = (g·(g·(g·g)))·D`. Then `D`, `far`, `near` all have critical point `x₀` and send every `k < x₁` to `g(g(k))`; `far` and `near` send `x₂ ↦ x₄`; `far(x₁) = x₃` and `near(x₁) = D(x₁)` with `x₂ < D(x₁) < x₃`. So for any pins `A'` below `x₁` the row `x₀, A' ; x₂, g²A' ; x₄` has two witnesses that differ on the level `x₁`, and rigidity fails with (κ, μ, ρ) = (x₀, x₂, x₄). `D` acts on the same pins with the smaller roof `x₃`, so the roof is raised, as in A-R2391. With `g = (1·1)·1` and `A' = [1]` the pins are `0, 1 ; x₂, y₂ ; roof` and the request is 2. The table-form module written for this did not compile when the target changed and was not repaired; it is in `archive/RoadWitnessRigidTable.lean.unbuilt`. A-R2391 (`RealizeCompletionNonrigid`, `RealizeCompletionRaise`) covers the result in Lean.

[computation, tables A₄, A₆, A₇] Reduction (i) of the brief is false: the multiples of `2^k` in `A_N` form a subalgebra, but it is not generated by one element in general (in `A₄` the eight even elements contain no one-generated subalgebra with more than four elements), so it is not isomorphic to `A_{N−k}`.

## Verification

`lake build LogicUnity.CrossRepo.RoadWitnessRigid` passed after the second round (3661 jobs, exit 0, `build.log`; the first-round log is `archive/build-round2.log`). The twelve printed axiom lists (`no_split`, `split_agree`, `bit_clear`, `upper_skips`, `same_residue`, `pred_word`, `succ_residue`, `reply_iff_orbit`, `cross`, `middle_replies`, `square_orbit`, `transport_third`) are `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`, no new axiom. No existing file was edited. The inbox modules of the desk notes were read, not imported.
