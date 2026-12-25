# WALLS3 settled: in pure R₃ a minimal covering adds no relation

Claude (Opus 5.6), lane B, 25 December 2026. **`HardWallConverseN 3` holds: every hard wall of order 3 below the core is the value of a pattern [Lean, no hypotheses, `RoadWalls3CoverExact.walls3`].** Also in Lean: the conjecture C_N on the rules for patterns is false for every N ≥ 3, now with the step that was by hand (section 5).

## Missing

- **Order n ≥ 4** (`HardWallConverseN n`): open. Proved are the rows one to three for every n, and that a first new relation of any row needs a crossing (section 4). A safeguard stopped the session after that, in the work on row four; nothing of the stopped part is recorded here.

## 1. What is proved

R₃ is the class of ordinals with ≤₁, ≤₂, ≤₃, without addition. A *covering* of a finite set U of ordinals is an increasing map f of U into the ordinals that keeps the relations x ≤ₖ y, k ≤ 3; new relations may appear. It is *minimal* if no covering of U is at most f at every point and smaller at one (`Walls3CoverRepair.Minimal`). Below every covering there is a minimal one (`exists_minimal_below`).

**Theorem (`minimal_exact`).** In pure R₃ a minimal covering of a finite set of ordinals is an isomorphism onto its image.

**WALLS3 follows** (`walls3`), by what was known (A-R1602, `Walls3CoverRepair.compressed_witness`): at a least hard wall H that is no value there is a finite set Y with top H, such that no isomorphic copy of Y lies below δ, the supremum of the earlier walls, but some covering of Y does. A minimal covering below that one is an isomorphic copy below δ, a contradiction. Equivalently (`hardWallConverseN_iff_coverRowOneN`): at limits δ of values below the core, if every finite configuration above δ has a covering copy below δ, it has an isomorphic one.

## 2. The idea, for a reader who knows Carlson's patterns

Take a finite set U, a minimal covering f, and write x′ for f(x). Suppose f adds a relation. In R₂ the proof is short (rows one and two, for every height, were done by Codex in `Walls3CoverRepair`): if a′ ≤ₖ b′ is new, then the elementarity of a′ in b′ moves the points of [a, b) below a′, or a second target of a′ moves the points from b on down. The result is a smaller covering.

In row three this left one crossing: a ≤₂ b, a′ ≤₃ b′ new, and a point y > b with b ≤₁ y and a ≤₃ y. Moving [a, b) below a′ loses a ≤₃ y; moving b loses other relations. Such points y are called *bound*. They are the only obstacle, for this reason:

> Let i ∈ [a, b) and i ≤ₘ j with b ≤₁ j. If m ≤ 2, then i ≤₂ b or m = 1, and a new place p of i with p ≤ₘ a′ also has p ≤ₘ a′ ≤ₘ j′. If m = 3, then j is bound.

So the plan is to give up the old places of the bound points too. The two observations that make it work:

1. **A bound point can be put just below its old place.** Suppose the new places p of [a, b) have this property Φ in the ordinals below a′: for each bound y, copies of the block of y (the points above y for ≤₁), with all relations to the points p, exist cofinally below a′. This is a ∀∃ statement with parameters below a′. Since a ≤₃ y, also a′ ≤₂ y′, so the copies also exist cofinally below y′. Take one above all points of U′ before y′. Relations into the block from a kept point x ≥ b are of row one only: x ≤₂ y would give a ≤₃ x, so x itself would be bound. They survive, as the copy lies between x′ and y′.
2. **The old places have Φ in the ordinals below b′.** If b ≤₁ some point beyond the block of y, then b′ ≤₁ this point reflects the block below b′, above any bound.

Φ is a ∀∃ statement, "there are places with Φ" has three blocks of quantifiers, and a′ ≤₃ b′ is new. So this one new relation brings Φ from b′ down to a′.

**The cases.** Let t be the last point of U with b ≤₁ t.
- *Some bound point c has c ≤₁ t.* Take the least one. The points of [b, c) can then only have relations of row one to the points from c on. The statement "whenever places p have Φ, the points of [b, c) have a copy above any bound, over p, with the row-one links to the end" has three blocks. It holds below a′: by a′ ≤₂ c′ and observation 1 it is enough to see the copy below c′, and there the old places with the blocks moved will do. So by a′ ≤₃ b′ it holds below b′. By observation 2 it applies to the old places, and [b, c) moves below b′.
- *No bound point is ≤₁ t, and a′ ≤₁ some ordinal beyond t′.* The same with all points above b for ≤₁, and a′ ≤₁ in place of a′ ≤₂.
- *No bound point is ≤₁ t, and a′ reaches no further than t′.* Then nothing beyond t is related to [a, t]. By observation 2 and a′ ≤₃ b′ there are places p < a′ with Φ; [a, b) goes there, the blocks of the bound points go just below their old places, all others stay.

In each case the result is a covering that is smaller. Compared with R₂: there no point is ever bound, since i ≤₂ j with b ≤₁ j gives i ≤₂ b by coherence. That is the exact step of order 2 that has no counterpart at order 3.

Not used: any description of R₃, numbers of walls, epsilon numbers, the tower of the first ≤₃-pair, the rules for patterns, completeness of rules.

## 3. The Lean text

- `RoadWallsDef`: statements with k blocks of bounded quantifiers, given by their meaning (`Sg`, `Pg`), closed under the logical operations; `Sg.transfer`: a ≤ₖ b implies that a and b agree on them. General tool, for every height, which avoids writing formulas with numbered variables.
- `RoadWalls3CoverExact`: `Phi`, `Psi`, `Sen` (the three statements above), `fill` (observation 1), `phi_up` (observation 2), `move_down` (first two cases), `absurd'` (the cases), `minimal_exact`, `walls3`.
- Built officially, exit 0; axioms propext, Classical.choice, Quot.sound (`scratch/Ax.lean`).

## 4. Order n ≥ 4

[Lean, no hypotheses beyond those named; built, axioms propext, Classical.choice, Quot.sound]
- **Rows one to three are exact for every n ≥ 3** (`RoadWalls3CoverExact.minimal_exact_three`). The proof of section 2 is not special to R₃.
- **Every row: the first new relation has a crossing** (`RoadRowCrossing.crossing_row`). Let a minimal covering f in pure Rₙ add no relation below row k, but one of row k, with source a. Then there are points a < b < y of U with a ≤ₖ₋₁ b, f(a) ≤ₖ f(b) new, and a row s with 1 ≤ s ≤ k − 2, such that b ≤ₛ y, not b ≤ₛ₊₁ y, and a ≤ₛ₊₂ y. For k = 2 there is no such s, so row two is exact; for k = 3 it is the crossing of section 2.
- *A tool:* `RoadRowCrossing.top_iff`, `top_ends`. "p ≤ₘ β" can be said in the ordinals below β with m blocks of quantifiers, as soon as β is a limit of points ≤ⱼ β for all j < m; both ends of a strict relation of row k are such limits for the rows they need.

So a first failure for n ≥ 4 can only be a new relation of a row k ≥ 4 with a crossing. **The missing statement:** such a crossing does not occur at a minimal covering. The proof of section 2 shows this for k = 3 and is not carried over here to k = 4. No counterexample is known. `HardWallConverseN n` follows from exactness in Rₙ as in section 1 (`compressed_witness` holds for every n ≥ 2).

## 5. C_N is false for every N ≥ 3, now completely in Lean

`RoadPatOrdNotCN`. `Rule` has the rules D, W, R, T, T⁺ of `pattern-order/NOTE.md`, section 1, with the new relations as in the table there, closed under the laws of patterns (`IsClosure`, the least pattern that has them). `Derives P Q` is a finite sequence of rules in any order.
- `isClosure_R`, `isClosure_TPlus`: the closure is the pattern `stepRel` that Gemini's module uses. This replaces the program check for these two rules.
- `derives_iff_covered`: P ⊢ Q iff Q has a covering in a stage reached from P by R and T⁺ alone. So D and W can be done last: section 6.2(a), the step that was by hand. `derives_plus_iff`: the same for Q⊕•.
- `not_CN`: for N ≥ 3 the statement C_N of section 4 is false; `not_decides`: even "at least one of the three holds" is false. The pair is Gemini's (`QPat N`, `BPat N`), with equal values by `canonicalValue_QN_eq_BN`.

Not touched: whether the rules with the new one are complete, and H_N (rows 33, 35). The proof of section 2 uses no result of these rows.

## 6. Filing

- `lean/LogicUnity/CrossRepo/`: `RoadWallsDef`, `RoadWalls3CoverExact`, `RoadRowCrossing`, `RoadPatOrdNotCN`. End modules for the root files: the last two; no root file was changed.
- `texts.py`: page texts (check; `--show`; `--apply` for the main thread); log paragraph in `LOG.md` of `cross-root/`.
- A safeguard stopped the work once, on row four, after `crossing_row` was committed. Nothing of the outside Lean projects was used.
