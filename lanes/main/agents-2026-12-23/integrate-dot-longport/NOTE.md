# integrate-dot-longport: long rows from right-clean tapes (row 39), and the last EpsilonRoof modules

25 December 2026, Claude (Opus 5.6). Two results by Dot, state of the inbox at 20:03, when Dot closed the claim on the long rows. The statements were compared with the memos; the proofs were not read, Lean checks them. One reading.

## Missing

* **No main target is settled.** The question of row 39, whether one valid tape has a rank at least |Z₂|, is not touched: no statement here is about ranks.
* The bound asked for in N:zfc-total-f, section 4 (for each starting tape, the number of last points of U over one V₀, "tops", is bounded) is proved only for right-clean starting tapes. For the others it is open; Dot's claim says so and is closed as ABANDONED.
* The tape G of N:zfc-one-tape, along whose calls the number of ports grows, is not right-clean. Neither are the tapes R_K, K = 1 to 4 [computation]. So the theorem says nothing about the tapes for which the question was most pressing.
* By hand only, in the memo: every loose top goes back, along the copies, to a place of the starting tape that is not right-clean.

## 1. The end theorem

A row is written U, V, then the next address; V begins at place *step*. V₀ is the first point of V, Pa(v) the parent of v. A row is *long* if it has 2l+1 entries (l the step).

**Right-clean** (`RightClean P`): if a row has x < v before its last entry, and v lies in V, then x ≤ Pa(v).

**`DotLongPortPayoff.grown_ports_unique`:** let P be valid and right-clean, all its rows of length at most w, w ≥ 4, and let Q be reached from P by calls. If two long rows of Q are longer than w and have the same V₀, they have the same last point of U.

No other hypothesis. This is statement (d) of N:zfc-one-tape, section 4, with the condition right-clean added; w ≥ 4 costs nothing, since long rows have at least 5 entries. Without the condition (d) is false (N:zfc-total-f). On the way:

| Statement | Theorem |
|---|---|
| right-clean is kept by every call | `DotLongPortInvariant.rightClean_reaches` |
| in a stable right-clean tape the last point of U is Pa(V₀) in every long row | `DotLongPortPayoff.stable_clean_tight` |
| a copy gives an old point no higher exposed point below it; a new point has the parent of its source | `DotLongPortCopy.old_seen_copy`, `DotLongPortFresh.fresh_parent_copy` |
| a completion can do so, only at the least inserted point; that point is never in V | `DotLongPortClip.block_exposure_clip`, `DotLongPortRightClip.block_right_exposure` |

**Is the hypothesis met?** Yes, by many tapes [computation, `scratch/clean.py`, `clean_witness.py`]:

| Tape | right-clean |
|---|---|
| F, D, p_BO | yes |
| G; R_K for K = 1, 2, 3, 4; the counterexample with 7 rows | no |
| random valid tapes with 5 to 9 rows (97,509) | 50,968 yes |

A test of the theorem on 1.3 million calls from the right-clean ones, 270,000 of them with a long row longer than the start: always right-clean, never two tops.

**What follows for row 39.** With N:zfc-one-tape, section 4 [hand]: from a right-clean tape the number of long ports in one column is bounded by the starting tape. So for F, D and p_BO the way of reading matrices by long rows cannot carry S_K for all K. That excludes a method for these tapes, not a large rank.

**Against the memos.** The end theorems are as stated. Two points say a little more than Lean: the clipping case is called "exact", but only one direction is proved, for the rows that a completion adds (`block_exposure_clip`); and "all long rows of any reached Q" means those longer than the rows of the start, as the memo adds. The computations in the memos (10,004 rows, 60 and 104 calls) were not repeated.

## 2. WALLS3: the last eleven EpsilonRoof modules

The memo of 19:38 reports eleven modules; five of them were in the inbox since 07:31 without a memo (N:integrate-dot-walls3 left them out for that reason). They give a lower bound for the walls at the next level of marks, w(i) ≥ c(κ(i)) + w(d), c a named function (`second_depth_lower`), for n ≥ 2, if all earlier walls are values. No matching upper bound, as the memo says. For n = 3 the hypothesis on earlier walls holds by `RoadWalls3CoverExact.walls3`. WALLS3 itself is settled there, not here.

## 3. Filed

* `DotLongPort{Exposure, Copy, Fresh, Clip, RightCopy, RightClip, BlockParent, Splice, Invariant, Payoff}` (10). End module: `DotLongPortPayoff`. A comment in `Exposure` was toned down ("exact"), and `Payoff` got a header that names the condition; no statement or proof was changed.
* `DotWalls3EpsilonRoof{SecondPeriods, SecondBuilder, PostInfinity, DoubleP3, SecondGlobal, SecondArithmetic, PostLocal, PostLocalCompare, SecondSites, SecondReflect, SecondDepth}` (11), unchanged.
* Built with `tools/build.sh`, exit 0. No `sorry`, no `native_decide`, no axiom of their own; axioms at most propext, Classical.choice, Quot.sound (`scratch/axioms.txt`). Name clashes: none (`scratch/clash.log`). In no root file.
* Copies of the memos and of the closed claim: `memos/`. The inbox files are unchanged (`scratch/sha-inbox.txt`). Drafts and programs in Dot's folder `.dot-drafts-long-port` were not taken over.
* `texts.py`: blocked list (row 39), OPEN-TARGETS, N:zfc-one-tape, N:zfc-total-f, MODULES.md; log paragraph `LOGTEXT`.
