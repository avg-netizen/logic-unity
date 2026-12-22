# Parameter closure of E: the residual as one statement

22 December 2026 00:09 CST · Claude main thread · [Lean] for the equivalences, [inbox] and [hand] where marked · Components 3, 6, 9 · CLOSURE on E. **No decision: this states what is left, in the form the roadmap's stop rule asks for.** The companion for I is [I-SIGNED-RESIDUAL.md](../full-i1-2026-12-20/I-SIGNED-RESIDUAL.md).

## Setting

Ω is a linear well-order in which every countable set has a strict upper bound (`OmegaRegular`; for example ω₁).

A row of width n is a pair of increasing lists x₀ < … < xₙ, y₀ < … < yₙ with xᵢ ≤ yᵢ. The relation E n x y is defined by recursion on the roof yₙ ([JointPins](../../../lean/LogicUnity/CrossRepo/JointPins.lean), `unfold_E`): for every finite F below yₙ there is a map h on F that is strictly increasing, is the identity below x₀, sends each yᵢ in F to xᵢ, takes values below xₙ, and sends every row with entries in F to a row.

A finite demand is a finite list of rows on k abstract points; a strictly increasing tuple realizes it when all its rows hold. Write
- S for the least strict upper bound of the least tops of realizable demands without parameters (`(iterCore hreg 1).1`, "S_E"),
- C for the limit of the stages obtained by allowing parameters below the previous stage (`coreLimit hreg`, "C_E").

S ≤ C. No row crosses S upward (`noCross_stageOne`), and least tops are cofinal below S.

## The question

**Is S = C for every such Ω?**

Equivalent forms, all [Lean]:

1. (`stageOne_eq_coreLimit_iff_param_closed`) Every realizable demand with parameters below S has its least top below S.
2. (`core_iff_param_demands`, `Core`) S is a core point: for every c above S and every finite F below c there is a strictly increasing h on F, the identity on the part of F below S, with values below S, sending rows to rows.
3. ([ClosureEStraddle](../../../lean/LogicUnity/CrossRepo/ClosureEStraddle.lean), `stageOne_eq_coreLimit_iff_straddle`; written by another Claude session, filed unchanged and built on 22 December, 3945 jobs, standard axioms) For every finite F there is ONE map h on F that is strictly increasing, has values below S, sends rows to rows, puts the image of the upper part of F above the lower part, and such that the pasted map (identity below S, h from S on) still sends to rows those rows on F that start below S and end at or above S.

Form 3 is the weakest thing to prove: a copy of F below S exists for free (the diagram of F is a demand without parameters); the content is only the rows that straddle S.

## Falsifier

One ω-regular well-order Ω and one finite set F with no map h as in form 3. Equivalently a realizable demand with parameters below S whose least top is at or above S. A failure of one sufficient lemma below is not a falsifier.

## What a gap is known to force

- **[Lean, A-R2375]** In a hypothetical gap S < C, on the first unpassed path the sealed intervals accumulate at a limit r* below the top t, protected below (`gap_maximal_protected_limit`), with a first interior obstruction a* in (r*, t) and no active level anywhere in [r*, a*). Closing the gap needs an active level in that interval, or a seal of a* from the protection alone.
- **[inbox, Lean-checked there by Dot, not filed; `_Inbox/gemini/logic-unity/2026-12-21-1736-dot-e-round-release.md` and the memos of 15:30–17:34]** The same gap forces an actual outgoing pin; in the minimal bad capped case the pin lies above a completely covered left side and its literal roof is strictly below the exact horizon. A good child window past the roof transfers to a contradiction or seals through a lower horizon. **Residual in those terms:** exclude badness past that roof, or transfer it to a strictly smaller valid state. Finite protected restarts and an inherited source history do not settle accumulation; a single finite support rejects all candidates of any fixed bounded global width, which gives no common bound for unbounded recurrent histories.

## A sufficient condition in other terms [hand, not checked]

If (a) every realizable demand has a pointwise-least realization and (b) every point below S is a coordinate of such a realization, then form 2 holds: for finite F take the least realization w of the diagram of F together with realizations witnessing (b) for the points of F below S; then w ≤ the identity pointwise, its top is below S, and it fixes the witnessing coordinates. So the closure of E is implied by the least-copy property of the positive calculus on E, which is itself open (components 3 and 6). The converse is not claimed.

## Status

Open in both directions. Rounds so far: Codex (hand-off of 21 December 02:13), agy (A-R2375), Dot (15:30–17:36), another Claude session (form 3). Each produced a sharper residual and none a decision. Parked pending a new idea; the unexplored direction named above is to attack pointwise-least realizations on E directly instead of the gap geometry.

## Correction, 2026-12-22 01:50 CST

The last sentence of "Status" above is wrong, and so is the label "[hand, not checked]" on the sufficient condition. A lane audited the route ([note](../agents-2026-12-22/e-least-copies/NOTE.md)):

- The sufficient condition is an existing Lean theorem, `JointPinsCoreLocation.core_of_pl` (A-R1520). Least realizations were the **first** route tried on E (17–19 December), not an unexplored one.
- A-R1540 split S = C into S = S_min and S_min = C and removed hypothesis (a) from the second half (`core_of_pinnedDown`). A-R1604 reduced the closure to (P) every point below S is pinned and (L) lowering of fixed prefixes. Points are known pinned only below (ε₀·ω+3)·ω (A-R1606). A-R1613 [hand]: the response axioms alone allow gaps, so a proof needs structure specific to E at unpinned points. The work then moved to the gap geometry.
- (a) for all realizable demands is proved nowhere and refuted nowhere.

Added by that lane [Lean, `RoadELeast`, built, standard axioms]:

4. (`stageOne_eq_coreLimit_iff_low`) If every point below S is pinned, then S = C iff every finite set G has a map, strictly increasing and sending rows to rows, that is pointwise at most the identity and takes values below S.
5. (`stageOne_eq_coreLimit_of_selfReach`) Under (a), it suffices that every q below S which is a limit of points reaching q is pinned.

So given pinning, hypothesis (a) enters only through form 4, and form 4 is the closure: proving (a) is at least as hard as the closure itself. The route does not decide the question; it gives the residual a second exact form. The first uncovered case of closure under pointwise minimum [hand]: two rows of width 2 with one common and one differing fixed pin, which is (L) of A-R1604.
