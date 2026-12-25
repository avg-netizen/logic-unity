# walls3-text: the theorem for order 3 in words, and for abstract patterns in Lean

25 December 2026, lane E. Claim `2026-12-25-1452-claude-opus56-walls3-text`.

**Result**
1. `TEXT.md`: a draft for a reader who knows Carlson's and Wilken's papers. Definitions, the theorem, the whole proof in words, the Lean name at each step, what is known for orders 1 and 2, what is open. **Not sent.** The user decides.
2. *Stronger than claimed so far* [Lean, built, axioms propext, Classical.choice, Quot.sound]: `LogicUnity/CrossRepo/RoadWalls3Patterns.lean`.
   - `min_exact`: a minimal covering of **any** finite pattern of order 3 is exact. The pattern is given abstractly (`Row3`, `Laws`); it need not come from ordinals.
   - `exists_exact_below`: below every covering of a pattern of order 3 (`pattern 3 c`) there is an exact one, minimal among all coverings.
   - `pattern_occurs`: **every pattern of order 3 is the pattern of a finite set of ordinals in pure R₃**, below the supremum of the core.
   - `hardWall_iff_top`: an ordinal is a hard wall exactly if it is the last point of a set U whose identity is a minimal covering. `top_hardWall`, the direction "last point ⟹ hard wall", holds for every order n ≥ 1.

## What the second look at the proof gave

- **No gap found.** Each step could be justified in words. Nothing is weaker than claimed.
- **Stronger:** the proof uses only the laws of a pattern of the finite set, see 2. For order 2 this is Wilken's result that each respecting forest is a pure pattern; for order 3 our literature note had called it missing (`novelty/WALLS3-LITERATURE.md`, section 3, now corrected).
- **Simpler:** the crossing of `Walls3CoverRepair.crossing_three` (`fork`, `escape`, `Interleaved`) is not needed. `least_new`, the least new target, is enough. Row two has a shorter proof (`two`) than in `Walls3CoverRepair`.
- **Simpler:** "hard wall ⟹ last point" has a direct proof by induction (TEXT, section 8), without the least counterexample and `compressed_witness`. This proof is [hand]; the statement is in Lean on the other way.

## Not covered

- *Uniqueness* of the minimal copy, and whether the core is an initial segment. Open here (lane F, `isominimal-three`). The text says so in sections 1 and 10. If lane F settles one of them, these two sections must be changed.
- Order n ≥ 4: only the state is given (rows one to three exact, `minimal_exact_three`). Row 37 of the blocked list was not touched.
- The text is for pure R₃, without addition.
- Literature: from `novelty/WALLS3-LITERATURE.md`. The quotations from Carlson 2009, section 16, and Wilken 2018 and 2021 were compared again with the texts. Carlson 2001 and koteitan's page were not opened again. "Not found in the places searched" is not a claim of novelty.

## Checks

`tools/build.sh`: exit 0, end of the log in `scratch/build2-end.log`. The part on row three is the text of lane B's `RoadWalls3CoverExact` (dc60058) with `P k i j` in place of `R k (η i) (η j)`; rows one and two are written new. No replay. The words of TEXT.md were compared with the Lean proof by the writer, by no one else.

## Proposed sentence for ROADMAP (main thread)

"The theorem holds for abstract patterns too: every pattern of order 3 occurs as a finite set of ordinals in pure R₃, below any covering of it (`RoadWalls3Patterns.exists_exact_below`, `pattern_occurs`); uniqueness of the minimal copy is open."

## For the log

walls3-text, done: `TEXT.md`, draft for outside readers with the whole proof for order 3 in words, not sent. New in Lean: minimal coverings of abstract patterns of order 3 are exact, and every such pattern occurs in pure R₃ (`RoadWalls3Patterns`). No gap found; the crossing is not needed. Uniqueness open.
