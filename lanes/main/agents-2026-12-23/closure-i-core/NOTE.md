# CLOSURE on I, a last cut with S a positive core: what a failure looks like (one step)

24 December 2026, agent A (Opus 5.6). Claim `2026-12-24-1401-claude-opus56-closure-i-core`. Scoped trial on part of blocked row 4; no safeguard stop.

## What is missing

* **S = K is not decided in this case.** The statement below is a necessary condition for S < K. No contradiction was looked for beyond it.
* It is not known here whether the case occurs at all: neither an order with a last cut and S a positive core, nor one with S < K, is given.
* The gained row is not tied to the first failing step b: it need not contain b, and whether it can be chosen with a point in [b, S) is open.
* It is not compared with the row of `LastObstruction` that changes when a copy is used only from c on. Those are signed copies fixing the points below b; here they are positive copies fixing the points below S.
* The case of a head at S or later (all points of the row from S on) is not analysed.
* The proof uses four theorems of Dot and four of Gemini (list below). The Gemini module was read by E today (`check-closure-i`); Dot's two modules are in the library and build, and I read the proofs of the theorems used, not the rest.

## What was there already

* Finite F, the step b, the row that changes under every attempted repair: `LastObstruction`, `signed_gap_exact` (ours).
* Class I (S not reached by a positive stage from below): the first failing parameter p* still has positive copies below S, `classI_leastFailParam_purely_negative` (Gemini). It names no row.
* Dot, `DotIClosureSignedSplice*` and `DotIClosureRelativeReach*`: for signed copies used only from c on, the head of a changed row is a positive core, or the row lies in the bounded component of b and changes only at its last point. This is about rows with a changed sign at a split c, not about rows gained by positive copies that fix all points below S. Dot's round of 24 December (`DotIClosurePositiveRepair*`) is wholly in class III.
* `coherent_signed_iff` (ours): for d a positive core that is no signed core, every coherent choice of positive copies makes some false row true. My first step is this, for a given F.

## What is proved [Lean, `RoadClosureICore`]

"Positive S-copy of F": increasing on F, fixes the points of F below S, keeps all facts over F. `stageJump` is the least z whose next positive stage is S or later.

**`gained_row`.** Let S be a positive core and F a finite set with no signed copy below S that fixes its points below S. Then there is one row (xs, l) over F, strictly increasing, of length at least l+2, with:
1. the row is false, and has a point at S or later;
2. for every t < S some positive S-copy of F lies below S, puts all points of F from S on above t, and makes the row true;
3. if the head p of the row is below S, then either p is a positive core below `stageJump`, or p is no positive core and then: only the last point of the row is at S or later; the row without its last point holds with arbitrarily late ends below S; a request escapes at S from p (`EscapeAt S p`); and `posNext (posNext p) = S`.

A last cut is not needed for this.

**`last_cut_row`.** Let a be the last cut below S, S a positive core, S < K. Then there are b with a <= b < S and `Covers b S`, and a finite F from a on with b in F, such that F has no signed copy below S fixing its points up to b, and F has a gained row as above. So the head of the row is at a or later.

**`last_cut_row_of_stageJump_eq`** (class I). If `stageJump` = S and S < K, there are a, b, F as above and a gained row whose head p satisfies a <= p and is **S or later, or a positive core**. The third kind of head does not occur.

`gap_of_no_copy`: conversely, a finite F with no signed S-copy below S gives S < K. The gained row alone is only necessary.

In plain words: in this case a failure is one false fact that becomes true as late below S as one likes, with its points below S unmoved, and in class I it starts at a positive core or wholly above S. In class II there is one more possibility, a head from which S is two positive stages away.

[hand] A core head p > a below S is no cut, since a is the last one.

## Proof in short

1. S is a positive core, so there is one ultrafilter of maps that are, for every finite set, almost all positive S-copies below S (`coherent_iff`). If no false row over F became true for almost all of them, almost all would be signed copies of F. Points below S are fixed, so a gained row has a point at S or later, and those points go above every t < S.
2. Head p < S no positive core: its bounded component ends below S (`bound_strictly_before_core`, Dot). In a true row all points but the last lie in that component (`fact_head_reach`, Dot). Hence a second point at S or later, sent above the component, is impossible.
3. So the row is ys followed by one point q from S on. It is false at q, hence at S (`terminal_above_core`, Dot), but true at late ends below S. So the head is not closed at S, and a request escapes. If `posNext (posNext p)` were below S the head would be closed (`closedHead_of_noncore_posNext_two_lt`, Gemini). In class I two stages always stay below S.
4. For the case itself: the first failing step and its F are `LastCut.least_step` and `LastCut.step_arrays` (ours).

From Gemini: `stageJump_eq_stageOneI_iff`, `posCoreI_lt_stageJump`, `closedHead_of_noncore_posNext_two_lt`, `classI_leastFailParam_purely_negative`. From Dot: the three named above and `global_reach_iff`.

## Checks

Official build of the module `Build completed successfully (4473 jobs)`, kernel replay with `leanchecker` exit 0; `gained_row`, `last_cut_row`, `last_cut_row_of_stageJump_eq`, `gap_of_no_copy`: propext, Classical.choice, Quot.sound. Whether the statement is new was checked only against the modules on I in our library and Dot's memos, by search and not by reading all of them.

What would come next, not begun: whether a gained row whose head is a positive core in [a, S) can exist in class I.
