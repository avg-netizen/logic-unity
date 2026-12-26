# WITNESSES · Full completions under Leveled

21–22 December 2026 · Main thread

A chart lists the critical indices in increasing order. The front consists of the admitted charts minimal in the pointwise order. A row is active when suitable with a nonempty request list. Its reply is the vector of images of the requested indices, in insertion order.

## At the pause on 22 December

* **R is false under Leveled.** A single requested address suffices. A minimal completed chart can project to a strictly dominated input, and the number of distinct minimal charts can increase. [A-R2444](../../../tracks/A-reflection-algebra/notes/A-R2444.md) gives the counterexample family and the consequence for settled schedules.
* **The whole front can be recovered.** Generate one label per distinct minimal chart of the settled tape. Retain every label through all legal histories, including labels whose current reading is dominated. [A-R2445](../../../tracks/A-reflection-algebra/notes/A-R2445.md) and [A-R2446](../../../tracks/A-reflection-algebra/notes/A-R2446.md) prove exact recovery, compatible words and minimum label count for deterministic schemes.
* **F remains open.** *(Overtaken on 25 December: F is false under Leveled, `Raised.not_universal`, by Codex; see [its note](../codex-2026-12-25/forward/NOTE.md) and N:integrate-evening. The rest of this page has the state of 22 December.)* The question is whether the first matching numeral chosen by the original solver always gives a minimal completion from a minimal input. After the first match, arbitrary finite patterns of minimal and dominated completions can occur in order, even with a least chart on each side. See [A-R2456](../../../tracks/A-reflection-algebra/notes/A-R2456.md). With a supplied minimal chart, one corrected list of words still works for every legal history.
* **A precise test for F on the raised family** is in [A-R2457](../../../tracks/A-reflection-algebra/notes/A-R2457.md). For each new endpoint $P$ from exponent parameter $n=4d$ onwards, compare lower-half matches at integer levels $P/2<z\le P$. Every bad match needs a good one at a higher level through $P$ or earlier at the same level. One failure refutes general F. Proving the comparison settles this family. The equivalence across endpoints uses the success below $4d$ proved in [A-R2450](../../../tracks/A-reflection-algebra/notes/A-R2450.md).

These results concern legal full completions of valid Qi tapes under Leveled. [Signed closure of I](I-SIGNED-RESIDUAL.md) is a separate open problem.

## Which choices matter

1. [A-R2388](../../../tracks/A-reflection-algebra/notes/A-R2388.md) characterizes the admitted charts over a fixed old chart. Each lift is specified by one feasible reply to the completed row. Over a minimal input, the lift is minimal exactly when its reply is pointwise minimal among the feasible ones.
2. [A-R2389](../../../tracks/A-reflection-algebra/notes/A-R2389.md) and [A-R2390](../../../tracks/A-reflection-algebra/notes/A-R2390.md) cover reloading and backtracking. Reloading the original solver preserves critical values on every full-completion history. Any admitted terminal chart can be reproduced from its projection by preselecting a subsequence of the terminal solver words.
3. [A-R2392](../../../tracks/A-reflection-algebra/notes/A-R2392.md) and [A-R2393](../../../tracks/A-reflection-algebra/notes/A-R2393.md) show that all initially active replies can be specified independently. One complete run determines their entire tuple and the old chart. The descending sweep is complete. Its endpoint is minimal over a minimal starting chart exactly when every initial reply is minimal. A corrected word list achieves this simultaneously on every history, with every coordinate at most the corresponding original value.
4. [A-R2394](../../../tracks/A-reflection-algebra/notes/A-R2394.md) reduces the converse for every history back to its fixed source tape to one finite projection. The projections of the minimal endpoints of the descending sweep equal the union of the projections from every legal schedule. This uses transport of minimal endpoints between complete schedules even over a nonminimal input.

## What to run given a tape or a chart

All names below belong to `LogicUnity.CrossRepo.RealizeCompletion`. A history uses only legal full completions, including empty requests. The theorems about the algorithm assume Leveled. No computations below need be made to apply the structural results.

| Data available | Definition | Certified interpretation |
|---|---|---|
| Tape P and supplied minimal chart x | [boundedList](../../../lean/LogicUnity/CrossRepo/RealizeCompletionFinite.lean) | Corrected list for every legal history. Computing the list itself requires neither a proof nor chart enumeration. |
| Same data | [failedRows](../../../lean/LogicUnity/CrossRepo/RealizeCompletionFailure.lean) | Exactly the initially active rows whose original lift is nonminimal. For each, `corrected` supplies a distinct minimal lift below it with the same projection. |
| Valid tape P and Leveled | [forwardFailures](../../../lean/LogicUnity/CrossRepo/RealizeCompletionVerdict.lean) | All minimal input charts with a nonempty list of failing rows. |
| Same data | [reverseFailures](../../../lean/LogicUnity/CrossRepo/RealizeCompletionVerdict.lean) | Minimal sweep endpoints with nonminimal projection to P. For each, `locate` extracts an actual failing one-step projection along the sweep. That step may be on an intermediate tape. |
| Same data | [Labels.labels](../../../lean/LogicUnity/CrossRepo/RealizeCompletionSettledLabels.lean) | Keep this list unchanged throughout the history. |
| A reached tape Q and that list L | [Labels.recover Q L](../../../lean/LogicUnity/CrossRepo/RealizeCompletionRecoverFront.lean) | Return exactly the distinct minimal charts at Q. |

The two failure lists being empty is equivalent to [bothChecks](../../../lean/LogicUnity/CrossRepo/RealizeCompletionDescent.lean) passing. The cost of computing the finite fronts may dominate the test. The universal statement still quantifies over every valid tape.

## Evidence boundary

The [requested middle computation](WITNESSES-MIDDLE.md) did not reach an input with top below 27, so it tested no insertion. [A-R2391](../../../tracks/A-reflection-algebra/notes/A-R2391.md) refutes general rigidity of the reply, even with arbitrarily many comparable alternatives. The construction raises an image on a previously admitted chart, producing a **nonminimal** input. The later construction in [A-R2455](../../../tracks/A-reflection-algebra/notes/A-R2455.md) gives arbitrarily many larger replies even on a **least** input. The outstanding question concerns the original solver’s first match. A counterexample needs a strictly smaller feasible reply there. Two different feasible replies alone are insufficient.

The results do not cover copy operations, general raw walks or selection of a unique chart from a bare tape.

## Verification

The [joint 22 December audit](../i1-witness-2026-12-22/CheckWitnessRound.lean) covers A-R2442–2457, including the reverse counterexample, the label repair and the raised family. The scoped Lake build passed with 4,537 jobs. The audit checked 49 modules and 766 declarations including 587 theorems. [Log](../i1-witness-2026-12-22/CheckWitnessRound.log). Run from the project’s `lean` directory.

```sh
audit=../lanes/main/i1-witness-2026-12-22/CheckWitnessRound.lean
awk '$1 == "import" {print $2}' "$audit" | xargs lake build
lake env lean "$audit"
```

### Earlier audit for A-R2388–2395

[A-R2395](../../../tracks/A-reflection-algebra/notes/A-R2395.md) records the counterexample locators and the precise universal equivalence. The [joint declaration audit](Check1644.lean) checks all 42 modules, with 830 declarations including 597 theorems. It allows only `propext`, `Classical.choice` and `Quot.sound`. The scoped Lake build and audit both passed.

From the project’s `lean` directory, the following reproduces the build and audit. The first command reads the module list directly from the audit.

```sh
awk '$1 == "import" {print $2}' ../lanes/main/full-i1-2026-12-20/Check1644.lean | xargs lake build
lake env lean ../lanes/main/full-i1-2026-12-20/Check1644.lean
```

## 22 December · Which word is chosen after raising the roof

[A-R2423](../../../tracks/A-reflection-algebra/notes/A-R2423.md) proves strict preference between the two words in A-R2391, also when only the row itself has a lower solution. The transport that **raises** a reply precedes every lift by a word first moving the old roof to the new one. The solver can choose an even earlier word. A later row must disallow the local lowering on a minimal chart. For any extension of `middle` the next three-entry row cannot do so. A later three-entry obstruction must start at the changed position and fail a specified triple test. [Audit](../i1-witness-2026-12-22/CheckSplit.lean).

[A-R2424](../../../tracks/A-reflection-algebra/notes/A-R2424.md) reduces a class of rows to stride one. This preserves every forward output and both individual failure tests on charts starting 0,1,2,4. [A-R2425](../../../tracks/A-reflection-algebra/notes/A-R2425.md) removes the need to relate the high and low words in the obstruction argument for `middle`. Even a single reply reaching a feasible lower roof forces a failing row at index ≥ 5 if the next row is a triple, of linked form, or the full stride-three row. The order of replies below all feasible roofs remains open. [Audit](../i1-witness-2026-12-22/CheckRows.lean).

## Ordered replies already on the front

[A-R2426](../../../tracks/A-reflection-algebra/notes/A-R2426.md) appends $2^k$ triples from zero and one from the old last address. With $D=2^{2^k}$, a top at most $D^4$ forces the old last value to be at least D. Starting it at $D^2$ attains the cap. This makes fixed prefixes with arbitrarily high roofs available on the front.

[A-R2427](../../../tracks/A-reflection-algebra/notes/A-R2427.md) transfers the entire chain of A-R2391 onto a minimal input by this construction, at any terminal active row including that of `middle`. Thus neither uniqueness on minimal inputs nor impossibility of the splitting on them can prove F. The larger transport strictly beats all simple lifts retaining the smaller reply. What remains is to control other words with the smaller reply. [Audit](../i1-witness-2026-12-22/CheckForce.lean).

[A-R2428](../../../tracks/A-reflection-algebra/notes/A-R2428.md) fixes the exact value `Force.start k` by testing $D ↦ D^2 ↦ D^4$. The explicit chart is minimal. [A-R2429](../../../tracks/A-reflection-algebra/notes/A-R2429.md) removes the entire suffix from the test and proves stabilization of the *least feasible* singleton reply. A different original selection at any sufficiently high stage refutes F. [Audit](../i1-witness-2026-12-22/CheckTowers.lean).

## Simultaneous minima from separate singleton tests

[A-R2430](../../../tracks/A-reflection-algebra/notes/A-R2430.md) varies the predecessor of the address of $B=2^{m+2}$, keeping the same minimal input and row $[0,1,B,E,p]/2$. At sufficiently high stages, F would force the selected word to minimize its image at every dyadic request $2,\ldots,B/2$ simultaneously, against all maps with critical index 0 and first two images B,E.

[A-R2431](../../../tracks/A-reflection-algebra/notes/A-R2431.md) identifies the first two minima with the least third and least fourth points attained by a single stride-one row starting B,E. A failure of synchronization, with two explicit earlier triple tests, would give counterexamples on minimal inputs at all sufficiently high roofs. The existence of such a failure is open. [Audit](../i1-witness-2026-12-22/CheckCommon.lean).

## A uniform origin for all old and new positions

[A-R2432](../../../tracks/A-reflection-algebra/notes/A-R2432.md) gives $\mathrm{Triple}(x_0,x_i,x_j)$ for every positive $i<j$ in **any** admitted chart. Gaps cannot contract, including at wide rows with a skipped source. [A-R2433](../../../tracks/A-reflection-algebra/notes/A-R2433.md) applies this to the spliced chart. Each reply slot must leave room for doubling the distance from the first entry at each remaining step. Excess at most one forces agreement at all slots. [Audit](../i1-witness-2026-12-22/CheckOrigin.lean).

## The least possible last point

[A-R2434](../../../tracks/A-reflection-algebra/notes/A-R2434.md) tests R over fixed earlier coordinates by domination at the least roof. At a terminal singleton the minimum must then remain unchanged at every higher tower stage. [A-R2435](../../../tracks/A-reflection-algebra/notes/A-R2435.md) shows that F and R together require the original selection at the least roof to attain the minima at every dyadic point from 2 through B. For B = 4 the local reverse test alone is exactly synchronization of the third and fourth minima. [Audit](../i1-witness-2026-12-22/CheckEndpoint.lean).

## 22 December · Full source intervals

[A-R2436](../../../tracks/A-reflection-algebra/notes/A-R2436.md) and [A-R2437](../../../tracks/A-reflection-algebra/notes/A-R2437.md) apply the common origin theorem to the image of the entire old chart. For initial value zero the roof is at least the owner times two to the **address difference**, with at least two extra units if the active row starts at address zero. For a positive image of the origin the binary exponents give a stronger test. At the specified low excess, all replies agree. A minimal completion cannot project strictly above a chart with these exact replies when the projection has the same image origin in the logarithmic test. [Audit](../i1-witness-2026-12-22/CheckGrowth.lean).

## 22 December · Earlier rows and the exact one-image test

[A-R2438](../../../tracks/A-reflection-algebra/notes/A-R2438.md) classifies all possible images at a cut s for words with critical index in (0,s). The least endpoint is determined by the lowest nonzero bit of s, or of its exponent at a power of two. [A-R2439](../../../tracks/A-reflection-algebra/notes/A-R2439.md) applies this when the cut lies above the positive predecessor of an owner and at or below its value. If the next value is too small for a crossing, the row has stride at least two and there is a corresponding earlier gap at a power of four. The predecessor value is at least eight. [Audit](../i1-witness-2026-12-22/CheckCuts.lean).

## 22 December · Least charts on both sides

[A-R2440](../../../tracks/A-reflection-algebra/notes/A-R2440.md) proves that attaining the common absolute lower bound on the roof forces the complete earlier chart and replies, for rows starting at a positive address. At a terminal row it gives least charts on both sides and both F and R. [A-R2441](../../../tracks/A-reflection-algebra/notes/A-R2441.md) supplies an actual family with any positive number of requests, chosen independently from a growing gap. [Audit](../i1-witness-2026-12-22/CheckDyadic.lean).

## 22 December · R fails with a single request

[A-R2442](../../../tracks/A-reflection-algebra/notes/A-R2442.md)–[A-R2444](../../../tracks/A-reflection-algebra/notes/A-R2444.md) exhibit a 39-row prefix and a family of forcing suffixes. Row 38 requests address 36. Before completion, exponents 56 and 57 at addresses 34 and 35 can drop to 48 and 49 together. A reply at most $2^{62}$ forces both to stay at 56 and 57. Consequently, a minimal completion projects to the larger input. The number of distinct minimal charts strictly increases. Every legal schedule reaching settlement still has a minimal endpoint over that input. This blocks any attempt to recover all minimal endpoints just by choosing words on the old front. [Audit](../i1-witness-2026-12-22/CheckReverse.lean).

## 22 December · A repair from a bare tape

[A-R2445](../../../tracks/A-reflection-algebra/notes/A-R2445.md) and [A-R2446](../../../tracks/A-reflection-algebra/notes/A-R2446.md) give a finite list of labels, unchanged along legal histories, each realized by a single fixed input deck. Generate `Labels.labels H P` once. At each later tape Q, `Labels.recover Q` on this same list returns its exact front by projection and comparison. A label yielding a dominated reading must be kept for later moves. This list has minimum possible length for deterministic families giving one chart per label and history. It permits exact agreement of words on every suitable row. The cost of generating the initial list can be prohibitive. [Audit](../i1-witness-2026-12-22/CheckLabels.lean).

## 22 December · Forward preservation at raised endpoints

[A-R2447](../../../tracks/A-reflection-algebra/notes/A-R2447.md) gives a stronger bound for triples. [A-R2448](../../../tracks/A-reflection-algebra/notes/A-R2448.md) forces a higher endpoint using one extra row. Both fronts have least charts. [A-R2449](../../../tracks/A-reflection-algebra/notes/A-R2449.md) reduces F at every choice of requests for these pins to a single finite equality at the last interior power, with unconditional cases under Leveled. [Audit](../i1-witness-2026-12-22/CheckRaised.lean).

## 22 December · Testing the numeral itself

[A-R2450](../../../tracks/A-reflection-algebra/notes/A-R2450.md) extends simultaneous agreement to $n<4d$ and gives a necessary triple below $8d$. [A-R2451](../../../tracks/A-reflection-algebra/notes/A-R2451.md) proves the exact arithmetic criterion. One column and a congruence determine the first row. A second congruence on that row is equivalent to F here. [Audit](../i1-witness-2026-12-22/CheckRaisedArithmetic.lean).

## 22 December · Tracing the first numeral between levels

[A-R2452](../../../tracks/A-reflection-algebra/notes/A-R2452.md) translates the entire matching set at an earlier endpoint onto a final interval at a later one. [A-R2453](../../../tracks/A-reflection-algebra/notes/A-R2453.md) proves uniqueness at the floor and reduces the verdict to the last level with a lower-half solution. [Audit](../i1-witness-2026-12-22/CheckLatest.lean).

## 22 December · How many larger replies can occur

[A-R2454](../../../tracks/A-reflection-algebra/notes/A-R2454.md) shows that all attainable patterns of exact replies recur among the lower-half matches at arbitrary integer heights. [A-R2455](../../../tracks/A-reflection-algebra/notes/A-R2455.md) gives as many distinct oversized singleton replies as desired on one forced least input. [Audit](../i1-witness-2026-12-22/CheckRecurring.lean).

## 22 December · Arbitrarily many changes of minimality

[A-R2456](../../../tracks/A-reflection-algebra/notes/A-R2456.md) proves that any prescribed finite sequence of good and bad matches can occur, in order, strictly after the first solver match on a tape with one request at the chosen row. The good examples also precede every translation from a specified lower endpoint. This rules out a bounded number of changes as a general solver argument. [Audit](../i1-witness-2026-12-22/CheckRaisedOrder.lean).

## 22 December · Remaining comparison

[A-R2457](../../../tracks/A-reflection-algebra/notes/A-R2457.md) reduces F over all layouts at raised pins to a comparison on one interval of heights per endpoint. A bad row at a level $z$ must face either a good row higher up through $P$ or an earlier good row at $z$. A failure suffices to refute general F. The converse is proved only for the raised family. [Audit](../i1-witness-2026-12-22/CheckWindow.lean).
