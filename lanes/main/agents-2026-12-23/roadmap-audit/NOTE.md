# ROADMAP.md read against the repository

23 December 2026, Claude (Opus 5.6). Read: ROADMAP.md at ac11f72 (14:08 CST), with its section "Decisions of the user". ROADMAP.md and the work of others were not changed. No target was worked on; targets on the blocked list appear with their state only.

Marks: **[checked]** statement and axioms read today in the compiled files, or a file looked up; **[note]** taken from a note or a claim; **uncommitted** means not in git. Ready text stands in quote blocks. Files here: `CROSS-ROOT-STATE.md` and `STAGE-3-STATE.md`, the present text of the two long rows as lists, unchanged, to be moved out of the table (section B).

Paths, A-R numbers and theorem names of ROADMAP.md: all exist, except short forms that need a folder (`ACTIVE-LANES.md`, `claims-audit/`, `NOTE.md` in FINITE PROOF) and one name from the inbox, `DotWitnessReverseBoundedCertificate` (`scratch/names.py`).

## A. Corrections, by importance

### 1. "When to change course": the rule can no longer apply

It asks for three things together. The second contains "RANK shows the calculus is no larger than Mixed". That is refuted by the same file: H is attained outside Mixed and R ≠ H (`attained`, `below_all`). So the condition for stopping cannot occur as written, whatever becomes of WITNESSES. (Of its first part: (R) failed, and labels repair it.) The new wording is a proposal, since it changes a rule:

> A failed prediction is informative and no reason to leave. State on 23 December: of WITNESSES one half, (R), failed and a finite list of labels repairs it, (F) is open; RANK has shown that the valid tapes go beyond Mixed; both CLOSURE lines are parked. We report to the user, and recommend the first language that has a proved representation theorem, if (F) fails and no label repairs it, neither Mixed nor a larger recursive class can be given least copies in the named calculus (decision 3), and the CLOSURE lines are still parked. That a target is blocked for Opus 5.6 is no reason to leave it. The user decides.

### 2. FINITE PROOF: the row is behind, says too much in one place, and holds an unasked decision

- "Not done: L1, L2, print-then-compile in Lean without ranks" is out of date. `GeminiFiniteProof{L1,L2,S2,Wired}` (**uncommitted**, note `agents-2026-12-23/finite-proof-wired/NOTE.md`) prove the whole chain: `wo_of_tree_wqo_uncond`, standard axioms **[checked]**.
- That note says that the proofs never use `HasRankRaw`. **This is not so [checked, `scratch/ChainPath.lean`]:** (8b) uses `digit_scope`, which is proved through `powerWord_val`, a statement on ranks. It is the only entry of `HasRankRaw`; L1 (`cmpPreorder`) is free of it. Identities of `NONote` are proved through ordinals below ε₀, as the note says.
- "Both ends are at the level of Ω³ (four-argument Veblen functions)": in the source, `CLOSE.md` §4, this is [hand + recalled], and the next lines say that the cited theorem is much stronger than the lower bound needs.
- "(the user may reverse this)" was not among the six questions.

Replace the state cell from "At its re-scoped stopping point" on by:

> **At the stopping point of its scope of 22 December:** a paper proof over RCA₀, graded [hand], in place of a formal one (Astra's recommendation, `lanes/astra/R-finite-proof-scope/REPLY.md`; the user has not been asked). The chain, both blocks at `epsStep 5`: KT(Σ), the WQO of closed terms over 4 constants and 4 ternary symbols under `Four.Emb` ⇒ WQO of legal sources under `Mixed.Cover` ⇒ WQO of recognized tapes under `Parse.covers` ⇒ no infinite descent in the canonical `QiCode` order. Upper part [Lean, no ordinals] (`RoadFiniteProofUpChain`, `covers_iff_emb`). Lower part [hand, tested]; the sequence maps [Lean through ranks] (`RoadFiniteProofReduce`). Since 23 December the whole chain is also in Lean, almost without ranks (`GeminiFiniteProofWired.wo_of_tree_wqo_uncond`; uncommitted; one lemma, `digit_scope`, still rests on ranks). **Calibration:** the order has type τ, the least fixed point of ξ ↦ φ(1,0,0,ξ) (`Calibration.qi_type`), and ε₀ ≤ φ(1,0,0,0) < τ (`RoadFiniteProofUpType`). KT(Σ) follows from Kruskal's theorem for ordered trees of branching ≤ 3 with wqo labels, equivalent over RCA₀ to ∀X (WO(X) → WO(ϑ(Ω³·X))) [source read in part: Buriola–Weiermann, arXiv 2511.11196v2, Thm 3.1; hand]. This is more than the lower bound needs; the strength of KT(Σ) is not known here, and no arrow is reversed. **Licensed:** two relative bounds for the covering principle (components 5, 8). **Not claimed:** a derivation in RCA₀ (the repository has no object theory; in ω-models every arrow is vacuous), exact strength, tightness, independence, consistency strength. `RoadFiniteProofOrder` does not build; nothing may import it. Notes: `NOTE.md`, `UPPER.md`, `CLOSE.md` in `lanes/main/agents-2026-12-22/finite-proof-comparator/`.

### 3. WITNESSES: a round of 35 notes is missing, and the end is garbled

A-R2423–2439 (committed) and A-R2440–2457 (**uncommitted**) are not mentioned, except for (R). Three places:

- In "Done": "on nonminimal inputs (A-R2391)" →
> on nonminimal inputs (A-R2391), and under `Leveled` also on minimal inputs of a suitable extension of each valid tape that ends in an active row (A-R2427)

- "Open": replace by
> **Open.** (F) On a pointwise-minimal input, is the reply of the original deterministic solver pointwise minimal among the feasible replies? **State [note]:** open. The Codex round of 22 December (A-R2423–2439; A-R2440–2457 uncommitted; `lanes/main/full-i1-2026-12-20/WITNESSES.md`) proves it for one family of steps and for part of a second, and gives an equivalent comparison for the rest of the second; no counterexample. On the tape `middle` it waits for an open exact value (MIXED-MINIMA).

- The paragraph "(F), lane result 2026-12-21" (about 500 words): delete from "(F) was unclaimed until" to the end. The sentence on Dot's (R) is superseded, the last two sentences are leftovers. Better, the whole paragraph becomes
> **Earlier lane results on (F)** (`RoadWitnessRigid`; `lanes/main/agents-2026-12-21/round2/witness-rigidity/NOTE.md`, `lanes/main/agents-2026-12-21/mixed-minima/round3/NOTE.md`): a least roof cannot be split by transport (`no_split`, `split_agree`); on `middle` the replies are described by orbits (`reply_iff_orbit`, `middle_replies`). Not settled.

### 4. CLOSURE: active, parked and "one more round" at once

The stop rule still orders a round that decision 1 says is over; "Next deliverable" asks for work; "both lines are unclaimed" is of 22 December, and there is uncommitted work of 23 December on E: A-R2458, `JointPinsClosureHorizon*`, `JointPinsClosureLimitHorizon`. A-R2458 itself says "E remains open" [note]. Replace "Next deliverable", "Stop rule (user)" and "State" by:

> - **Parked, both open (decision 1).** Both lines had their last round; a new one needs a new idea. Work of another model that is under way is not stopped. Residuals, each with its falsifier: E in [`E-RESIDUAL.md`](lanes/main/claude-2026-12-22/E-RESIDUAL.md) (`ClosureEStraddle.stageOne_eq_coreLimit_iff_straddle`), I in [`I-SIGNED-RESIDUAL.md`](lanes/main/full-i1-2026-12-20/I-SIGNED-RESIDUAL.md) (`signed_gap_exact`, `signed_gap_tested`).
> - **Tried:** I, two rounds (A-R2376–2387, A-R2396–2397). E, the inbox rounds of 21 December and least realizations (`RoadELeast`, `lanes/main/agents-2026-12-22/e-least-copies/NOTE.md`), no decision. Uncommitted, 23 December: A-R2458 and `JointPinsClosure{Horizon*,LimitHorizon}` on E, partial by their own account.

If the list is to show what is worked on, move the section out of "Active targets" to a heading "Parked, open"; MIXED-MINIMA and FINITE PROOF belong there too.

### 5. The work of 23 December has no target; one measure is approved but has no row

"Rule for targets" asks for claim, component, settling condition and use. Stage 3 took about ten lanes today without such an entry, and the row MEASURE, COITERATE under Pruned still says "at their stopping points … a named consumer needs more". CROSS-ROOT, the main line, stands in the Queue. New row for the Queue:

> | ONE MEASURE | Approved by the user on 23 December (decision 6). (a) The comparison of two levels L_δ[U], L_δ'[U'] in its usual form. (b) A finite calculus for the iterates with addition, then with membership. State: stage 3; `lanes/main/stage-3/EXPOSITION.md`, section 9 | 1, 7, 11 | (a) the theorem for all sets and all lengths, or a reason why it stops at ample ones; (b) which patterns occur, comparison and recovery, with least copies scored by decision 3 |

In the Pruned row, "Reopens if": "a named consumer needs more; for MEASURE and COITERATE this is ONE MEASURE".

### 6. WILKEN-BRIDGE stands under Pruned, the user says "not closed"

Its two conditions also differ ("nothing else is left" against "a translation target names its source"). Move the row to "Later, each behind a gate":

> | WILKEN-BRIDGE | A translation between the native rows and Wilken's arithmetic. Known: agreement through φ(1,0,0,0,0) and for finite arities below SVO under stated hypotheses (A-R2294–2296, 2317, 2323); μ at all epsilon indices is not identified. Its first consumer, HEIGHT, is done without it | lowest priority (user, 23 December): when nothing else is left to formalize. The first step is to name source, target and the operation to be transported |

Under Pruned, "formalizing Carlson or Wilken without a consumer" gets "(WILKEN-BRIDGE: see Later)".

### 7. The header

State, records and audits are two days old. A clean build and a kernel check have been made since. Replace the paragraph "State brought up to …":

> State of 23 December 2026, 14:08 CST. Through A-R2439 the notes are committed; A-R2440–2458 (WITNESSES, CLOSURE on E) are uncommitted and quoted as such. CROSS-ROOT, stage 3 and Track A: through the entries of 23 December in `lanes/main/cross-root/LOG.md`. The targets were chosen on 21 December by the Claude main thread (Fable 5.2) and Astra 6.3 high; the user's decisions of 23 December stand near the end. Current holders: `_Inbox/gemini/logic-unity/ACTIVE-LANES.md`. Earlier text: `lanes/main/roadmap-2026-12-17/`.

In "Three records": after PROGRESS.md add "for CROSS-ROOT, stage 3 and Track A in `lanes/main/cross-root/LOG.md`"; "the standing user decisions listed under Pruned" → "the user's decisions (the section of 23 December, and those listed under Pruned)".

In "Most statements …": replace "Neither of us rebuilt the sources" and the sentence on **(user)** by

> On 23 December the committed statement files of CROSS-ROOT were built from nothing (3624 files, 3219 of this project; `lanes/main/agents-2026-12-23/first-reader/NOTE.md`), and the kernel accepted 699 modules `RoadCrossRoot*` again (`recheck/NOTE.md`). Rows were read against their theorems in audits 5 to 22.

No mark **(user)** is then left except in "Stop rule (user)" (point 4).

### 8. Stage 3: missing hypothesis, results under "Lacks", addition not recorded

- Ω well-ordered is asked only for the bound 2^#Ω. `rankIso`, `absolute_of_few` and `no_absolute_of_rank` need it too **[checked]**.
- "Lacks: the finite calculus for a structure with addition": for points it is there (`all_named`, `cmp_iff`, `cmp_primrec`, `recover_plus`) **[checked: statements, not definitions]**. Patterns with addition are missing.
- Half of the column "Lacks" lists what is proved. New row: section B.

### 9. RANK

- "Settles. (W) yes: test (b) negative, R < b₈" holds for n = 6 only. `Reaches.refutes`: for n ≥ 2, R < b₍ₙ₊₂₎ **[checked in the source]**. →
> (W) yes for some n ≥ 2: test (b) negative, R < b₍ₙ₊₂₎; for n = 6 this is R < b₈.
- "(a′) An upper bound for R … no candidate" and stage 2c "an upper bound for R without a measure" are told apart from what is known nowhere: with displays R ≤ sup bₙ ≤ D, and displays follow from a normal measure or from I3 (`full_of_rank`). →
> (a′) An upper bound for R, or for narrowSup 6, without displays, or one with a notation. With displays, so under a normal measure or I3 (`full_of_rank`), R ≤ sup bₙ ≤ D, a countable ordinal.

  In stage 2c: "an upper bound for R without a measure or I3, or one with a notation".
- Delete "Held by Dot …"; the header sends the reader to ACTIVE-LANES.md. In "Open", after "leaves `w(n) < R` to prove", add "(that R is then additively principal is `available_principal`)".

### 10. Decision 3 against two other places

- Pruned, "A universal single least unlabelled chart": "the finite minimal front replaces it" →
> the finite minimal front is reported beside it, as the second score (decision 3), and does not replace it; named decks keep their own leastness theorem
- MIXED-MINIMA, "Settled by": a tape with two incomparable minimal charts would settle the unlabelled question only. Add "(unlabelled score)".

## B. The two long rows, shorter

Move the present text to `lanes/main/cross-root/STATE.md` and `lanes/main/stage-3/STATE.md`: drafts `CROSS-ROOT-STATE.md` and `STAGE-3-STATE.md` here. `scratch/split.py` cuts the cells at full stops and semicolons and checks that the pieces give the cell again, so no name and no hypothesis is lost.

**CROSS-ROOT, state cell** (1200 words now; other cells stay):

> A partial computable map taking a tape P alone, halting whenever P is valid of rank α < H, and returning an accepted name for α. Exact statement: `MainQuestion`, also from plain definitions only (`mainQuestion_iff`). **Open.** Solved for the tapes of the class `NamedC tabS`, which contains `OrdK` (`names_named`, `names_ordK`). Membership in `OrdK`, `OrdC`, `OrdW`, `OrdA` has a test that halts on every valid tape with a rank (`ordK_test`, `ordC_test`, `ordW_test`, `ordA_test`). One comparison of ranks is never wrong and halts exactly on the pairs `Comparable` (`compare_ranks`), among them all pairs of `OrdW` and of `OrdK`. The ranks of `OrdK`, `OrdC` and `OrdA` are exactly the ordinals below `height εF` (`ordK_ranks`, `ordC_ranks`, `ordA_ranks`), but some valid tapes with such a rank are outside `OrdA` (`sevenT_spec`), and calls lead out of it (`call_out`, `farQ_spec`) [Lean]. **Also open:** a name for every tape of `OrdC` or `OrdA`, which would need blocks for all epsilon numbers below H; the comparison for all their pairs; limit rows over chain bases (`RestK`: compared, not decided); prime limit tapes that reach a transient call and are not described; whether every valid tape has a rank (yes under a normal measure); useful running times. Exact forms: `RoadCrossRootMainOpen`. First reading `lanes/main/cross-root/START-HERE.md`; in words `EXPOSITION.md`; by question `README.md`; all classes, names and limits `STATE.md`; by date `LOG.md`, all there. Some parts are blocked for Opus 5.6 agents (`lanes/main/BLOCKED-OPUS56.md`); that does not close them.

Out of date in the long text (to be corrected after the move): "State 23 December 01:40 CST" and "in the two audits" (audits 5 to 18, except 10, are also on this row); in the last list of open points, "uninscribed steps of stage ≥ 1" and "two cuts in one word" are reported as done by Gemini, not filed and not checked [note: blocked list, entries 9 and 10].

**Stage 3, "Has":**

> One normal measure; nothing on several. **Names** (normal measures on all subsets of a well-ordered Ω): two names give the same measure below U iff they agree on a set in U; Mitchell's order and the rank are read off the names at almost all points; at most 2^#Ω measures lie below U; W is below U iff it belongs to the ultrapower by U (`same_iff`, `below_iff`, `rankIso`, `card_pred_le`, `mitchell_iff_mem`); one name of W for all measures above it, if the rank of W is at most #Ω⁺ and at most #Ω measures share it (`absolute_of_few`). **Comparison** (θ regular, uncountable and above the numbers of functions; both iterates along θ well-ordered; no large cardinal): a set in both iterates is large in both or in neither (`Measured.compare`; the size condition is needed, `size_needed`); under the same rule one iterate is an initial part of the other (`Short.initial_part`); for the rule `pairRule` the sets of the iterate below an ample E are the sets of ordinals of L_E over the club filter (`Short.iterate_sets`). This applies to a U that is a normal measure for the sets and functions with a number below δ, δ a closed limit of closed ordinals (`inner_initial`, `inner_sets`; for ample δ these sets are the subsets of κ in L_δ[U], `numb_level`). **Calculus** (θ regular, uncountable): finite names with primitive recursive comparison for the points without parameters of every iterate, for the order (`named_iff_free`, `nlt_iff`, `nlt_primrec`) and for order and addition (`all_named`, `cmp_iff`, `cmp_primrec`, for primitive recursive orders of the indices), with recovery of the shifts (`recover_iter`, `recover_plus`); for patterns of points over the order the four benchmark results (`occurs_iff`, `least_copy`, `agree`) [Lean]. Transfinite Mitchell rank below the order type (A-R1495, 1521, 1588, 1610). All names and hypotheses: `lanes/main/stage-3/STATE.md`; in words: `EXPOSITION.md` there. The results on L_δ[U] and on addition are not audited.

**Stage 3, "Lacks":**

> Several coherent measures; two-sided strength. Comparison: an example without a measurable cardinal, all sets in place of sets of ordinals, other δ and lengths that are not ample, the translation from numbers below δ to functions in L_δ[U] in Lean. Names: one name for all measures above W when more than #Ω and at most 2^#Ω measures share its rank, or the rank is above #Ω⁺ (it can fail above 2^#Ω, `no_absolute_of_rank`). Calculus: patterns with addition; anything with membership. A unique least copy for patterns with moving maps is refuted, already with one map (`one_mover`); the minimal copies along ω are a computed finite list (`minCopies_iff`, `minCopies_primrec`), which is the second score of decision 3; which patterns occur depends on the order of the indices (`not_along_nat`).

Row 2c (550 words) and MIXED-MINIMA (540) can be cut in the same way. For MIXED-MINIMA the state is: the stem has the least chart [0,1,2,4,256] (`stem_least`); addresses 5 onward wait for exact values that are open in the literature (`gain_least_of_admitted`); details in `lanes/main/agents-2026-12-21/mixed-minima/`.

## C. Smaller points

1. **Footnote under the stage table:** "The theorem behind each entry of 'Has' … table in stages/NOTE.md". That note is of 12:15. It does not cover the entries added later: names for measures, both calculi and the comparison in stage 3, the laws over all orders in Track A. → "The theorem behind each entry of 'Has' as of 23 December 12:15 …; later entries name theirs."
2. **Stage 2c**, "names with comparison on the class `CompositeInput` at the epsilon base": less than is known; the row CROSS-ROOT has every supported base (`BasesName`).
3. **Track A, "all four families":** two lists are in use [note, `track-a`]. The charter's four are patterns of resemblance, dilators and ptykes, Laver tables, idempotent ultrafilters. The four with proved laws are pins, idempotents of the limit of the tables, ordered-list idempotents and critical names. Row TRACK A, Gate: replace "for the four families" by "for four families over ℕ (pins, table idempotents, ordered-list idempotents, critical names), not the charter's list, which has patterns of resemblance and ptykes". The cell gives a state, not a gate; the gate is `Limit.Exact` for the strong form.
4. **RECOVER:** "The main thread's claim … Dot claimed …" are holders of 22 December. Delete. State: open; one paused attempt, nothing proved (`agents-2026-12-23/recover-pair/NOTE.md`).
5. **Grades:** [computation], [inbox] and "uncommitted" are used and not explained. Add: "[computation] result of a program, not proved · [inbox] checked where it was made, not filed here · uncommitted: in the working tree only". "Components" are those of `I1-PROGRAMME.md` §4; the file does not say so.
6. **"Blocked" has two meanings.** In stage 2b, WITNESSES and MIXED-MINIMA it means "waits for an open value". Write "waits for", and keep "blocked" for Opus 5.6.
7. **Decision 2** agrees with "Where this is going". Stage 2b, "Lacks", is shorter than that test: add "strength bounds from both sides; an account of comparison under iteration".

## D. Read against the user's decisions

| Place | Result |
|---|---|
| Stop rule in CLOSURE | contradicts decision 1: point 4 |
| Pruned: WILKEN-BRIDGE | contradicts decision 4: point 6 |
| Pruned: single least chart | contradicts decision 3: point 10 |
| Pruned: MEASURE, COITERATE; the Queue | behind decision 6: point 5 |
| TWO MEASURES | agrees |
| Active list, RANK and WITNESSES | agrees with decision 5 |
| "When to change course" | cannot apply any more: point 1 |
| Sentences that close a target only because it is blocked for Opus 5.6 | none found. "Blocked" and "park" in MIXED-MINIMA and WITNESSES give a mathematical reason (an open value); see C6 |

## E. Not checked

The statements of settled rows were compared with their theorems by audits 10 and 16 to 22 and were not read again. The inbox and the claims of others were not read, so nothing here says who holds what today. CLOSURE, RANK (W), WITNESSES (F), MIXED-MINIMA beyond the stem and RECOVER: state only, from notes. Sources were not opened.
