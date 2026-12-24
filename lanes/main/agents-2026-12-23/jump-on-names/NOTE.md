# The epsilon steps on names: what `JumpP` needs beside `NamesC`

24 December 2026, agent D (Opus 5.6). Claims `2026-12-24-1622-claude-opus56-jump-on-names-2.md` (this text) and the earlier `*jump-on-names*`, which ended without a result (that note is commit 7557fea). Part of blocked row 1, taken up again with the user's permission.

Modules: `RoadCrossRootJump.lean`, `RoadCrossRootJumpLow.lean`, `RoadCrossRootJumpChain.lean`.

## What is missing

* **`NamesC`, `NextP`, `JumpP`, and names for `OrdJ` and `OrdE` are open.** All results on them here have a hypothesis about tapes for the epsilon numbers in the gap [φ(ω,φ(ω,0)), C).
* **Whether these tapes exist is open**, also without asking for a table. Nothing here builds a tape in the gap; that belongs to row 25.
* **Point 2 is half answered.** `NamesC` gives `NextP` if the gap has blocks with their ε-jump in the cone, and `JumpP` if it has starting tapes. Whether `NamesC` alone is enough, with no word about tapes, is open.
* **Point 3 is by hand only**, and it is about names of ordinals in general, not about the tapes of the programme. It does not say that `NamesC` is too weak.
* There is no partial program for `JumpP` without `NamesC` (for the next epsilon number there is one, `next_known_top`).
* The second form of starting tape, used from C on, is not brought to the first form.

## The condition (point 1) [Lean]

A **starting tape** for ε_a is a block W of rank ε_d with d ≤ a < d+ε_d such that `W ++ segK 0 W (slot W)` is in the cone: W, then its own copy on one stub row (`Start true W d`). It is enough that `W ++ [stub p, back p (p+1)]`, p = slot W, is in the cone (`start_of_feed`; this is the form in `TABLE-CONDITION.md`).

Why it works: one index run over W with the digits of y gives ε_(d+y) for every y < ε_d, with its ε-jump in the cone (`run_ok`). If ε_(d+y) is the last epsilon number up to x, then ix x = d+y+1, and ix x + am k n is still below d+ε_d. So a search for W and a name of y, tested by comparison with x, finds the answer (`jump_of_starts`).

| Statement | Lean |
|---|---|
| Starting tapes exist for all epsilon numbers below φ(ω,φ(ω,0)) and from C to H (from C on in a second form, `Start false`) | `starts_known` (`spine_below`, `spine_above`) |
| A computable table of starting tapes for the gap gives `NamesC` | `namesC_of_startTab` |
| The same table gives names for `OrdE`, so for `OrdJ` and `JumpP` as well | `ordE_of_startTab` |
| `NamesC` and the existence of starting tapes in the gap give `JumpP` and names for `OrdE`; no table is needed | `jump_of_gap`, `ordE_of_gap` |
| A computable table of starting tapes for the gap ↔ `NamesC` and such tapes exist | `startTab_iff` |
| The table asked for by `namesC_of_phiOmTop_gap` ↔ `NamesC` and its blocks exist | `jumpTab_iff` |

The last two lines say where a table is really used: only for `NamesC`. With `NamesC` one can test on names whether a rank is an epsilon number (ω^x = x), so all tapes can be listed.

## The next epsilon number (point 2) [Lean]

* `next_of_exists`: `NamesC`, and for every ε_a in the gap some block with its ε-jump in the cone, give `NextP`.
* `next_known_top`: without any hypothesis, a program that is never wrong and answers for every x whose last epsilon number up to x is outside the gap [φ(ω,φ(ω,0)), C). `ordJ_of_table_top`: the reduction for `OrdJ` with this gap.

## Why names, comparison and operations alone are not enough (point 3) [hand]

**Claim.** There is a system of names for all ordinals below ε_(ω²) in which comparison, sum, product and power are computable, and the next epsilon number is not.

*Proof.* Let E be the set of all ω·e + m with m = 0, or m ≥ 1 and program e ends at exactly step m. E is decidable and has order type ω². Take the ordinals whose iterated Cantor normal form uses only epsilon numbers ε_i with i ∈ E; name them by these normal forms.

* Comparison is computable, since the order of the indices is.
* Sum, product and power are computed on normal forms in the usual way, and every epsilon number in the result already occurs in one of the arguments. So the set is closed under them.
* The least named epsilon number above ε_(ω·e) is ε_(ω·e+m) if program e ends at step m ≥ 1, and ε_(ω·(e+1)) if it does not end. A program for it would decide which programs end.
* These calculations use only the order of the indices. So the order isomorphism from E to ω² carries the names, with the same operations, to all ordinals below ε_(ω²). ∎

What follows: a proof of `NextP` from `NamesC` has to use something about the tapes. `next_of_exists` does.

## Whose work it rests on

* Below φ(ω,φ(ω,0)): `GeminiCrossRootEpsTransfinite` and `GeminiCrossRootFreeBaseVeblen` (by Gemini; statements read by us, N:integrate-gemini-4). Their tapes before the last index run are used as they stand.
* From C on: the induction of `GeminiCrossRootEpsBlocks` (by Gemini), copied into `RoadCrossRootJumpChain` with another conclusion.
* No second reader yet.

## Checks

Official build of the three modules: exit 0, no `sorry`, axioms propext, Classical.choice, Quot.sound. Replay with `leanchecker`: exit 0 for all three.

## Suggested page texts

**`lanes/main/cross-root/STATE.md`** (a correction). `eps_block_in_cone` gives the blocks in the cone, not with their ε-jump. In the gap the existence with the ε-jump is not proved, and by `jumpTab_iff` it is what a table needs beside `NamesC`.

* Old: "the blocks exist (`eps_block_in_cone`), the program is missing for those from φ(ω,φ(ω,0)) on and below C"
* New: "the blocks exist in the cone (`eps_block_in_cone`), and with their ε-jump below φ(ω,φ(ω,0)) and from C on; from φ(ω,φ(ω,0)) on and below C both this and the program are missing"

**`ROADMAP.md`**, row CROSS-ROOT:

* Old: "For `OrdE` certain epsilon steps on names are needed as well (`ordE_iff`)."
* New: "For `OrdE` certain epsilon steps on names are needed as well (`ordE_iff`); one table settles all of them if its blocks also carry a copy of themselves in the cone (`ordE_of_startTab`, no second reader yet), and once `NamesC` is known the existence of such blocks is enough (`ordE_of_gap`)."

**`MODULES.md`**:

* `Jump`: The epsilon steps on names, from starting tapes. `ordE_of_startTab`
* `JumpLow`: Starting tapes below φ(ω,φ(ω,0)). `spine_below`
* `JumpChain`: Starting tapes from C on. `spine_above`

**Import**: one line is enough, `import LogicUnity.CrossRepo.RoadCrossRootJump`.
