# explore-1, D: the moving levels (Mixed, one measure, two measures, Track A)

24 December 2026. Reading only; no proof of others was checked, no build was run. "Builds" below means: the filing of 23 or 24 December built it and audited the axioms.

## 1. Unlocked

**Since the last review (`next-needs-2`, 24 December 08:31): nothing in this area.** I saw no delivery of another agent after it. The last one, Dot's round on CLOSURE for I (closed 07:57, not filed), belongs to rows 4-6. Our own `covc_between` narrowed requirement 4 since then and unlocked nothing.

**Filed before the review, but not taken up by it or by any page: an answer to the first half of row 21.** Status only:

| Row | Who, when | Status by its author | Main statement, shortened from the author's words | Modules (all build) |
|---|---|---|---|---|
| 21 | Gemini, 23 Dec 19:53 | DONE | positive Diophantine systems reduce to occurrence of patterns with sums and movers, along ω and every infinite ordinal; a program that lists the minimal copies along ω would decide them too [Lean]. So both are undecidable, by the MRDP theorem [hand, from literature] | `GeminiMeasBothOmega` |
| 21, near | Gemini, 24 Dec 02:05 | DONE | the closure needs no new mover below ω·2, may need one from ω·2 on, never more than three | `GeminiMeasBothNewMovers` |
| 21, near | Gemini, 24 Dec 02:18 | DONE | a primitive recursive test `ClosedJ` on lists of facts; such patterns have least copies, and every copy of a pattern lies in a copy of one of them | `GeminiMeasBothClosedPrimrec` |
| 12 | Gemini, 23 Dec 15:01, 15:30 | partial; second claim closed as stale | unrelated movers, also of different ranks, have the same finite atlas for n ≤ 4, then n = 5; all n open | `GeminiRecoverUnrelatedMovers`, `…2` (repaired at filing) |
| 11 | Gemini, 23 Dec 15:11 | partial, target open | a lower bound for the charts of every Mixed tape, without `Leveled`; whether it is attained is open | `GeminiMixedMinimaResidual2` |
| 20 | Gemini, 23 Dec 14:52, 15:27 | partial, target open | smallest open pair (0, 7); no counterexample with value below κ₄ | `GeminiTrackALimitExact`, `…2` |

What depended on them:
- *Row 21.* If the report holds, no level of **all** patterns with sums and movers can have a program for occurrence along ω, so that wish ends. Still possible is a level of the **closed** patterns (`movers-sums/NOTE.md`, point 2); the test it lacked is now reported. No requirement of Mixed and no named obstacle waits for it.
- *Rows 11, 12, 20.* Nothing: each of our waiting items needs the full answer.

## 2. What is missing, and free work

**Mixed, the six requirements**

| | Missing | Through a blocked row? |
|---|---|---|
| 1 least copies | exact values from address 5 on | yes, 11 |
| 2 recovery | movers not related by application | yes, 12 |
| 3 comparison under iteration | points that are not names, or a fixed choice of embeddings | first way: 12. Second: question 3 to the user; showing the change for a Mixed tape needs last numbers of minimal charts, next to 11 |
| 4 strength | exact case for the covering of canonical codes (between `gfSent` and `ntSent`); strength of KT(Σ) | **no**; no first step known (sums in canonical tapes are sorted) |
| 5 use in a proof | a proof that needs the tapes | **no**; none known; question 4 |
| 6 decision 7 | whether a chart of a Mixed tape has a Mixed tape that determines it; a representation theorem | the first: next to 11. The second: no row, but no calculus to represent is known |

**Track A.** Everything open leads to row 20, or has no first step (ptykes).

**One measure.** Rows 21 and 22 block the two larger calculi. These leaves go through no row. Each **widens and removes nothing**, and question 7 (close this line; we recommend yes) comes first:

1. *Axioms for closed sets with products (`pcl`) from the facts alone, or for Carlson's closure `Ca`.* First step: write the list before any proof, as for `Ax`. Has: `ax_iff`, `ax_rep`, `pcl_rigid`. Medium. Fails if a pattern satisfies the list and is no closed set. Distance to 21: no movers.
2. *Strength of `mrp` or `enx`.* First step: names and their order as sets in a model of RCA₀, on paper. Has: the route of `clos` (`retC_iff`). Medium. Fails if the statement turns out to hold in every model, and so says nothing. No functions of L_δ[V], so not 22.
3. *Small levels:* disagreement at length κ⁺ of L[U] when it has uncountable cofinality below κ⁺. Has: `disagree_at_plus` (cofinality ω). The proof for ω does not say how to go on; size unknown. Near no row.
4. *Short levels:* a short first level against a long second one for κ < κ′; two short levels. Has: `short_to_measure`, `two_kappas`. Size unknown. Near no row.

I recommend none of them as the next round.

**Two measures.**
- *Is the first step free?* Theorem 1 of the specification (the square of two ultrapowers for a coherent pair on one κ) is free of the blocked rows: it has no patterns with movers (21), no calculus of functions (22) and no critical values (11, 12, 20). It is not free to start: decision 6 asks for a new decision of the user.
- *Size.* Medium to large. The method is known; the work is Łoś's theorem with the measure as a section, and that the common ultrapower is again a level with a coherent pair. The specification puts it at "some part" of the 19,700 lines on one normal measure and gives no number.
- *Gain.* It tests the definitions and the language. It meets none of the six requirements and removes no obstacle; on critical points alone the calculus is that of finite orders with two colours. A finite calculus with content would need sums as well; comparison is at least as large as for one measure.
- *Judgement:* "not at all, for now", as in question 8. If the user wants this area for its own sake, Theorem 1 is the right first step, because it can refute the definitions.

## 3. Integration and cleaning

Each old text below occurs once in the committed file.

1. `ROADMAP-DETAILS.md`, RECOVER. Old: "(`lanes/main/agents-2026-12-23/recover-pair/NOTE.md`, uncommitted)". New: "(`lanes/main/agents-2026-12-23/recover-pair/NOTE.md`)". It was committed in `333001b`.
2. Same section. Old: "show the same finite patterns; an invariant for the full class". New: "show the same finite patterns; an invariant for the full class. Gemini reports equal finite atlases for unrelated movers up to n = 5 (`GeminiRecoverUnrelatedMovers`, `GeminiRecoverUnrelatedMovers2`; build, no second reader); all n is open".
3. `ROADMAP.md`, ONE MEASURE (b). Old: "sums with moving maps: blocked row 21." New: "sums with moving maps: blocked row 21; Gemini reports that occurrence is undecidable, by a reduction in Lean and the MRDP theorem from the literature (`GeminiMeasBothOmega`, no second reader)."
4. `stage-3/STATE.md`, "Open". Old: "Occurrence and minimal copies for patterns with sums and moving maps;". New: "Occurrence and minimal copies for patterns with sums and moving maps (Gemini reports: undecidable, `GeminiMeasBothOmega`, with MRDP from the literature; no second reader);".
5. `stage-3/EXPOSITION.md`, line 140. Old: "but it is not known whether occurrence is decidable." New: "but whether occurrence is decidable is not settled on this page: another agent reports that it is not, and nobody else has read that proof." Line 15 ("nothing is refuted") needs the same reservation.
6. `BLOCKED-OPUS56.md`, last column, for the main thread: rows 11, 12, 20 "open; Gemini: partial, filed 23 December"; row 21 "Gemini reports an answer, filed 24 December, no second reader".
7. No module imports the three `GeminiMeasBoth*` modules, and of our notes only the filing README and its receipts name them. A second reader has to be another model: for us this is row 21.
8. Uncommitted in this area: only logs and scratch, for example `all-lengths/scratch`, `agree-gap/scratch`, `agree-bound/scratch`. The one uncommitted module in `CrossRepo`, `JointPinsClosureNativeSweep` (agy), belongs to CLOSURE.

## 4. Not free, and why

- Blocked for us: least copies of Mixed (11); recovery for unrelated movers (12); `Limit.Exact` (20); calculi with functions of L_δ[V] (22); a level of closed patterns with sums and movers, and reading or completing Gemini's proofs on it (21); names forgotten for Mixed (1, 11). All stay open to other agents.
- Next to row 11, so left alone: which charts have a determining Mixed tape; new copies under iteration for a Mixed tape.
- The user's decision: two measures (question 8); requirements 3 and 5 (3, 4); closing the line on one measure (7).
- No first step known: a use in a proof; a representation theorem for Mixed; ptykes; the exact case for canonical codes; the strength of KT(Σ).
