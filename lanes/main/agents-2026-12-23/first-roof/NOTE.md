# The first new wall of order 3, and a law for epsilon numbers (WALLS3)

Claude (Opus 5.6), subagent, 25 December 2026. **No hard wall lies strictly between L·ω and v; the first new wall is H = v = L·ω + L. The argument is a law for every order n ≥ 2: the number of a least counterexample is a limit of epsilon numbers.** All in Lean, two modules, no second reader. No safeguard stopped this work.

## Missing

1. `HardWallConverseN 3` was open when this was written; it is proved since the afternoon of 25 December by another way (N:walls3-cover-row). For n ≥ 4 the law of section 3 is still of use.
2. The law excludes a least counterexample. The value δ·ω + δ itself is proved only for number E, not for later epsilon numbers.
3. For limits of epsilon numbers there is no conjecture for the value, and nothing was tested.

Notation as in N:integrate-dot-2-walls: T target of the first proper ≤₃-pair, C = `canonicalAnswer 2`, E = `boostLimit` the least epsilon number above C, L = T·E, w(i) the hard wall number i below the core, H = w(E), v the value of x < a < t < y with x ≤₂ y and a ≤₃ t.

## 1. The test against order 2 at ε₀

In order 2 the wall number ε₀ is ε₀·ω + ε₀ (`lhVal_eps0`). The same form, with L for ε₀, was the conjecture. Step by step:

| Step in order 2 | Counterpart for L |
|---|---|
| ε₀ is ≤₁-minimal and a limit of walls | yes: `boost_frontier_min1`, `boost_frontier_limitWalls` |
| ε₀ ≤₁ ε₀·ω | yes, from L ≤₁ L + ρ for ρ < L by shifts (`Base.reach_top`) |
| **relations computed by the closed formulas for R₁ and R₂ (`RnWilken313.agree`, `R1_off`, `pair_lower`, `mu_realizes`)** | **none: there is no such formula in order 3** |
| the points above ε₀·ω look like those above 0 | the general shift lemma `mainStructuralLemmaN`, once L·ω has no ≤₂-target in the next L points |
| ε₀·ω ≤₂ ε₀·ω + ε₀ | `Base.rowTwo_top` |
| nothing smaller realizes the pattern | `nested_ge` (from Dot's comparison) and L ≤₁ L·ω + L |

So the only step without counterpart is the closed formula. What replaces it is `Base.no_short`: if L·ω ≤₂ L·ω + e with 0 < e < L, take a pattern whose value W lies between e and L. It has copies above every point below L·ω, hence by ≤₂ one between L·ω and L·ω + e, and shifting that copy down puts it below W. This needs only that values are cofinal below L.

## 2. The first new wall (`RoadWalls3FirstRoofValue`)

- `first_roof_value`: **H = L·ω + L = v.** Lower bound for H: L ≤₁ L·ω + L (`Base.rowOne_top`). Upper bound for v: L·ω ≤₂ L·ω + L, with copies of the first ≤₃-pair in between.
- `no_wall_between`: no hard wall strictly between L·ω and v. `first_roof_canonical`: H is a value.

Stated for the canonical presentation of R₃.

## 3. The law (`RoadWalls3EpsLaw`, every n ≥ 2)

1. **Reach.** Let L be ≤₁-minimal, with values of patterns cofinal below L, and L ≤₁ L + ρ for ρ < L (`Base`). Then L ≤₁ L·ω + L and L·ω ≤₂ L·ω + L. Nothing about E is used.
2. **Least counterexample.** Let H₀ be the least hard wall that is no value, δ the supremum of the walls before it. Then H₀ ≥ δ·ω + δ (`least_ge`). For every pattern P with a copy below δ there is a pair x ≤₂ y < δ with a copy of P strictly inside (`nested_below`). For otherwise the least such y is a value in [δ, H₀], and no wall lies in [δ, H₀).
3. **No nested pair.** Let i be the number of H₀, b < i, and suppose no epsilon number lies strictly between b and i. Take for P the pattern of w(b). Then no such pair exists (`no_nested`): by the two recurrences for walls, every y below δ moves down by a shift that keeps the pair.
4. Together: **i is a limit of epsilon numbers** (`least_missing_index_limit_of_epsilons`).

What is special about E: only that Dot's comparison gives the least pattern v explicitly. The law itself does not need T or Dot's tower; from Dot's round it uses `least_missing_wall_index_epsilon` (i is an epsilon number).

## 4. What is left

- `converse_iff_limit_of_epsilons`: for n ≥ 2, `HardWallConverseN n` ⟺ w(i) is a value for every i that is a limit of epsilon numbers and the number of a wall.
- `converse_three_iff_limit`: for n = 3 the same, only for i > E.

**Residual statement.** Let i > E be a limit of epsilon numbers that is the number of a wall, all earlier walls being values. Is w(i) a value? The first such i is the supremum of the first ω epsilon numbers after C.

Why the present argument stops there: a contradiction needs a pattern P that does not occur strictly inside a ≤₂-pair below δ. By `nested_below`, at a least counterexample every pattern with a copy below δ does occur there. One needs another shape of pattern whose first copy ends at the wall, and a lower bound for the reach of δ beyond δ·ω + δ. This should again be sought as one law for all such i.

**Does it bring `HardWallConverseN 3` nearer?** Yes in kind: this is a law and not one more step; it removes all epsilon numbers that are not limits of epsilon numbers at once. No statement on how much work is left follows from it.

## 5. Filing

- `lean/LogicUnity/CrossRepo/RoadWalls3EpsLaw.lean`, `RoadWalls3FirstRoofValue.lean` (imports the first, `RoadWalls3FirstRoof` and through it Dot's 30 modules). End module for the root files: `RoadWalls3FirstRoofValue`; no root file was changed.
- Built (`scratch/build-summary.log`); the main theorems use only `propext`, `Classical.choice`, `Quot.sound`. Name check: `scratch/clash.log`.
- Rows 33 and 35 of the blocked list were not touched.
- Page texts: `texts.py` (check; `--show`; `--apply` for the main thread), log paragraph `LOGTEXT`.
