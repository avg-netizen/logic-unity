# The epsilon steps on names: ended early

24 December 2026, agent D (Opus 5.6). Claim `*claude-opus56-jump-on-names*`. Part of blocked row 1.

**Why it ended.** The coordinator ended this target after lane B was stopped by a safeguard on row 1 (`one-copy`). This lane was not stopped itself.

## What is missing

* **Everything that the claim asked for is open.** No Lean was written, no module and no draft; nothing was built. There was reading of the library and a plan by hand.
* Open: whether the table for [φ(ω,0), C) that would give `NamesC` also gives `JumpP`; whether `NamesC` alone gives `NextP`.
* What is proved on this subject is in N:names-orde (`ordE_iff`, `ordJ_iff`, `next_table`, `next_known`, `ordJ_of_table`).

## What the plan was

All of this is by hand and unproved.

1. **From the table.** The condition on the table speaks of a block with one ε-jump after it. The tapes that are reached from there seem to have ranks below the next epsilon number only, so I saw no way from this condition to the longer steps. The plan was to ask for a little more: tapes in the cone where a block of rank ε_a is followed by a step that reads the block itself. From such tapes the library's index rule (`epsilon_add`) gives ranks ε_(a+b), and a search with a test on names could give the steps. For the known parts, below φ(ω,0) and from C on, the plan was to look for such tapes in the proofs that exist there (`GeminiCrossRootEpsLevel`, `GeminiCrossRootEpsBlocks`).
2. **From `NamesC` alone.** That a candidate is wrong can be found by a search: an epsilon number in between has a name. For the other half I had no search.
3. **A reason why names, comparison and operations alone are not enough.** The plan was a set S of ordinals, closed under sum, product and power. Its epsilon numbers are those with index ω·e, and those with index ω·e+m where program e ends exactly at step m ≥ 1. A program for the next epsilon number inside S would decide which programs end. This would be a statement about S, not about tapes, and not that `NamesC` is too weak.

## Pages

No texts to suggest. No module, so no import line.
