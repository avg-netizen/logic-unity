# Roadmap to the full I-1 programme

State of 24 December 2026, 01:45 CST. This file says which goals are worked on, what is done and what is missing. It is a short version: every sentence that was cut stands unchanged in [`ROADMAP-DETAILS.md`](ROADMAP-DETAILS.md), under the same headings. If a sentence here says "with hypotheses", the exact statement is there.

**How to read it.** *Details* means the same heading in `ROADMAP-DETAILS.md`. `N:x` means `lanes/main/agents-2026-12-23/x/NOTE.md`. Notation (C, U, R, H, D, S, K, total F, …): Details, "Notation".
**Grades:** [Lean] filed with a passing check · [lane] checked in a lane file, not filed as a module · [source] read in a paper · [hand] argument, not formalized · [conj] conjecture · [computation] result of a program, not proved. uncommitted: in the working tree only, not audited. *Not audited*: no second reader of the statements; some were read by the main thread.
**Other records.** Where each proof stands: `lanes/main/cross-root/LOG.md` for CROSS-ROOT, stage 3 and Track A, `lanes/main/full-i1-2026-12-20/PROGRESS.md` for the rest. Who holds a target: `_Inbox/gemini/logic-unity/claims/`; file a claim before you start and release it when you stop. The user's priority and method (`I1-PROGRAMME.md`, "Priority") and the user's decisions stand above all of these.

## Rule for targets

Keep a target only for a named need that nothing already meets. "Open" is not a reason. To add one, state the claim, the component of `I1-PROGRAMME.md` (section 4) that needs it, what settles it either way, and what uses the result. When a need is met, move the target to "Pruned" in the same commit, and keep its results.

## Where this is going

I-1 asks for a finite calculus of embedding patterns that mirrors the large-cardinal hierarchy and can be used in proof theory. The model is Carlson's calculus of order two. It has four parts: which finite patterns occur, unique pointwise-least copies, a computable comparison of names, and agreement between different hierarchies on the patterns they share [source: Carlson 2009, 2011; Details]. The next step he named are structures "with embeddings which move ordinals" [source: 2001, §13].

**When is a level finished?** It needs all of these:
1. a recursive finite calculus with those four results, hypotheses stated;
2. a theorem saying which embeddings the patterns recover;
3. comparison under iteration, where that applies;
4. strength bounds from both sides;
5. a use in an actual proof;
6. by decision 7: `Level.Types` and `Level.Few`, or a representation theorem for an independently specified calculus of finite closed structures (full text below).

Track A also needs one construction that yields its four families and carries a theorem between them.

**No level is finished** (stage 0 is a control case without moving maps and is not counted). With the copies that are meant (seeds that fit the movers, dyadic charts), no level whose patterns contain moving maps passes the whole test. Points 1 and 2 are one definition, `Level.Passes`, with five parts [Lean, `RoadCrossRootMainBench`, audit 26]. It does not judge the choice of patterns: with constants as patterns, empty examples pass it (`tag_passes`) [lane, N:audit-26]. Points 3 to 5 are not in the definition.

| Level | Five parts of `Passes` | Decision 7 | Pointer |
|---|---|---|---|
| Stage 0, language without zero and sum | yes, `zero_passes` [Lean] | both conditions [Lean, audit C1] | N:test-content |
| One measure, order; patterns are lists of names | yes, for the points with a name, `order_passes` [Lean] | no | N:benchmark-test |
| One measure, finite closed sets with order, sums and marks (`clos`) | yes, along all well-orders, `clos_passes` [Lean, audit C1] | representation theorem `clos_rep` [Lean, audit C1] | N:closed-sets |
| Order with moving maps, all patterns | no: least copies fail along every infinite order (`oneMover_not_passes`) [Lean]; the second score of decision 3 holds along every infinite ordinal (`movers_front_all`) [Lean, second reader N:audit-front] | no | N:movers-front |
| Order with moving maps, class `closedMovers` | yes, along all infinite ordinals [Lean, audit 33] | no: `Types` fails, and its condition is no closure of sets [Lean, not audited] | N:mover-rep |
| Order, relations defined from moving maps (`mrp`) | yes, for all ordinals, `mrp_passes` [Lean, second reader N:audit-movers] | representation theorem `mrp_rep` [Lean, second reader]. Its content is that of weak orders, its embeddings are few. Its closure is one of several natural ones: "all points fixed with y" alone has no least copies (`clF_no_least`), both together give the same content with one more mark (`mrb_passes`, `mrb_rep`) [Lean, not audited, N:closure-fixed]; which one is right is a matter of judgement | N:mover-rep |
| The same with the maps in the patterns (`mmp`) | yes, `mmp_passes` [Lean, second reader N:audit-late] | representation theorem `mmp_rep` [Lean, second reader]. But the named maps are only labels: they add no condition on the copies (`mmp_expand`); whether the level counts is a question to the user | N:mover-maps |
| `mrp` with first point 0 and one named map S of the indices (`nmv`): S acts on the exponents of normal forms by a strictly increasing h : ℕ → ℕ and adds a fixed β < ω^ω in front, for example ω·ξ and β + ξ | yes iff h is computable, `nmv_passes_iff` [Lean, second reader N:audit-named]. Without the condition that copies start at 0 the level of 1 + ξ has a pattern with three points and no least copy, so it fails | not yet: `Types` fails, its patterns cannot say that a point is not a value of S; the richer level `rep S` has the theorem for β + ξ and ω·ξ. Here the map adds conditions on the copies unless it is the identity (`info_iff`). All names have values below ω^(ω+ω), and all worlds from there on have the same patterns. On the iterates of one L_δ[V] the fact S x = y says that the map between iterates given by S takes κ_x to κ_y (`takes_iff`, `takes_any`), but all levels L_δ[V] have the same patterns (`two_same`): nothing is said about V or κ [Lean, not audited, N:named-iterates] | N:named-mover |
| `rep S`: order, 0 and one named map S, S = β + ξ (every ordinal β) or ω·ξ; patterns also say which points are values of S | yes, `add_passes`, `mul_passes` [Lean, second reader N:audit-rep] | representation theorem `closed_rep` [Lean, second reader N:audit-rep]. Restriction `closed_parts` only for properties that depend on the type of the closed set around the points; this excludes "part of a copy of P" (`restr_not_inv`), which a weaker hypothesis includes (`gen_parts`) [both Lean, `RoadCrossRootMainBenchNrpGen`, not audited]. Closure (0, stops, preimages of S) written down before these proofs, but the stops are computed with all movers, not with those that respect S. With those, for ω·ξ, a finite set has a finite closed superset iff its points are below ω^(ω+1) (`hull_iff`), and the embeddings of `rep S` do not keep the closed sets (`no_calculus`): negative, criterion fixed beforehand [Lean, not audited, N:mul-movers]. For the present closure a reason was found afterwards: a set is closed iff *zero*, *value of S* and *tight* mean the same inside it as in the world, for every strictly increasing S (`abs_iff`); the choice of these three facts is a choice. For ω·ξ the type of a closed tuple decides what the embeddings can do with it (`mul_det`); for β + ξ, every β > 0, it does not (`add_undet`). Whether this meets decision 7 is for the user to judge. Iteration: as for `nmv`, except that the map given by S keeps the richer patterns iff S is the identity (`its_selfE`) [Lean, not audited, N:rep-complete]. `Few` and `Lies` hold, `Types` fails. For ω·ξ each pattern has at most one copy below ω^ω (`mul_rigid`) Strength over RCA₀ [N:named-strength, N:named-models]: ω·ξ adds none [hand]; for β + ξ, all β together, "each pattern with a copy has a least one" is equivalent to BΣ⁰₂ and one comparing function to IΣ⁰₂ [Lean, in every model, `lea_iff`, `cmp_iff`; definitions not audited]; for β with a fixed number of terms RCA₀ is enough. | N:named-rep |
| Mixed, charts as copies | least copies open: MIXED-MINIMA, blocked row 11 | not reached | Details |

**What the embeddings of `mrb` can show at most:** every fact about finitely many points that these embeddings keep and reflect, such as order, comparison of distances and which finite partial maps extend to a mover, is a fact about finite weak orders of steps with one mark, and occurs below ω^ω if at all (`ceiling`) [Lean, second reader N:audit-rep; N:closure-fixed]. This is no bound for everything defined from order and movers: named movers are not covered, nor are relations that these embeddings do not keep, and some of those are defined from order and movers alone. One such relation, "the first point that can stay when x goes to y", gives a level `enx` with the five parts and a representation theorem, names exactly for the points below ω^(ω²), and that number as its ceiling (`enx_passes`, `enx_rep`, `enx_names`, `ceilingN`) [Lean, not audited, N:exponent-next]. It sees which exponents are successors and which are limits, no more; its closure contains choices. The general step is proved: a calculus on the exponents with ceiling γ gives one with ceiling ω^γ (`lift`); from order alone it gives ω, ω^ω, ω^(ω^ω), …, and the names of all stages are exactly the hereditary Cantor normal forms below ε₀ (`tower_names`, `tower_all`, `tower_cmp`) [Lean, second reader N:close-readings; N:exponent-lift]. So this step, repeated from order alone, gives the known notations below ε₀ and nothing else; no further level of this kind is started. This is no bound for order and movers in general. The step accepts any such calculus as its start, and the interface alone bounds nothing: with constants there is a calculus with a ceiling above ρ for every infinite ρ whose points a program can list without repetition and compare (`any_ceiling`) [Lean, `RoadCrossRootMainBenchElfCst`, not audited]. Not covered: other starts, closed sets of another form. Relations that no stage of this line sees: y = ω^x, and the reflection relations ≤₁ and ≤₂ of stage 0 (`not_steps_pow`, `one_not_steps`, `two_not_steps`). For one measure: what is defined from the points κ_x, their order and the maps given by increasing maps of the indices is a statement about the indices, the same for all κ, δ and V (`points_only`; close to a tautology). A bounded formula with parameters from L_δ[V] cannot tell apart two tuples of points of the same order (`same_truth`), so it gives no relation on the points beyond order; which formulas hold does depend on V: κ_x is in the image of A iff A ∈ V (`param_iff`). One reflection relation defined by increasing maps of the indices has as core an initial segment of (ε₀, ≤₁) (`rf_core`) [Lean, second reader N:stage-3-final; N:beyond-steps; `param_iff`: `RoadCrossRootMainBenchBysSee`, not audited]. So patterns on the points alone say nothing about the measure, and no such level is planned. Not covered: other elements of the iterates, unbounded formulas, κ_x compared with x, maps between iterates that do not come from the indices, several measures.

Other calculi, among them products and sets of all patterns: Details, "3. One measure".

### Stages

The stages organize work. They are not a chain of implications or of consistency strengths. The theorem behind each entry of "Has", with its hypotheses: N:stages (not for 2a, nor for results after 12:15 on 23 December).

| Stage | Has | Lacks |
|---|---|---|
| 0. Pure R₂ | The four benchmark results, without zero and sum; the height C identified independently; a primitive recursive well-order of type C; cut-elimination heights and a consistency reversal in the ambient logic [Lean, N:stages]. | Nothing as a control case. |
| 0+. Higher rows, arithmetic | Partial order-three comparison, signed positions, WQO criteria on height ideals [Lean, with hypotheses, N:stages]. | Global recognition and comparison. WALLS3 is parked. |
| 2a. Native E and I | Joint rows, completion, invariance, countable cores; positive closure on I (A-R2312) [as filed, Details]. | CLOSURE (blocked rows 4–6); signed occurrence; least copies; effective comparison; rank calibration. |
| 2b. Recursive Mixed | From the raw tape: recognition, exact comparison, a canonical representative, a chain name for the exact rank, a translator that runs; a ranked β-calculus on the canonical tapes (A-R2313; not tested against requirement 5); structural WQO (on terms, not on rows); base change; the least chart of the stem [Lean, with hypotheses, N:stages]. In words: `lanes/main/mixed/EXPOSITION.md`. | MIXED-MINIMA (row 11); RECOVER (row 12); a weak-base result (paper proof [hand], see FINITE PROOF); strength bounds from both sides; comparison under iteration. Valid tapes attain ranks that no Mixed tape has, H among them [Lean, `RoadRankADiagonal`]. |
| 2c. Unrestricted Qi tapes | Validity decidable; ranks for all valid tapes under I3 or a normal measure; comparison under one root that passes a test; names on `CompositeInput`; under total F the list of all minimal charts [Lean, with hypotheses, N:stages]. | CROSS-ROOT; a WQO monotone for the rank beyond some classes; an upper bound for R without a measure or I3, or with a notation. Under total F some valid tape has no least unlabelled chart [Lean, `Counter.no_least`]. |
| 3. One measure: levels L_δ[V] | For every limit δ > κ, well-founded iterates of L_δ[V] are levels again, and two of the same length θ, θ regular, uncountable and above δ and δ′, are comparable (`limit_compare_theta`) [Lean, second reader N:audit-late, N:all-lengths]. From κ⁺ on, κ determines the levels and the measure on them (`unique_plus`) [Lean]; below κ⁺ not for all δ, if κ has a normal measure on all its subsets [Lean, N:disagree-mixed]. | The gaps under ONE MEASURE; several measures; strength from both sides. |
| 3. One measure: calculi | Finite closed sets with sums: representation theorem, five parts, a list of axioms [Lean, audit C1]; for names, derivable in RCA₀, as one sentence of second-order arithmetic with seven parts: every finite set lies in a copy of a datum, uniqueness, occurrence, least copies along well-orders, comparison, agreement, recovery [Lean, second reader N:audit-sentences, N:formal-sentence, N:completeness; the derivation exists by the completeness theorem, it is not written down]. The representation theorem itself (closed = copy of a datum) is not in that sentence; it is derivable as a second one [Lean in scratch only, N:audit-sentences]. Order with moving maps: see the table above. | A use in a proof that needs the calculus: none for the present levels. The best candidate, a partition property of ordinals with sums and products, has a direct proof from normal forms [Lean, N:use-in-proof]; a use would need a level whose comparison of names is not known beforehand; for moving maps, strength (for `mmp` and `nmv` the patterns on the points of the iterates see only the indices, so comparison under iteration says nothing about the measures, N:named-iterates); blocked rows 21 and 22; a calculus that says something about the measure itself (`lanes/main/stage-3/EXPOSITION.md`, sections 4 and 5). |
| 4. Strong, Woodin, supercompact | Admission ideas only. | Everything. |
| 5. I3 and I2 | About I3 only: moving elementary maps of a limit rank with Laver's laws, total F, ranks for all valid patterns, membership iterations and their comparison, factorization of movers [Lean, with hypotheses, N:stages]. | Recognition of abstract data; the strength of the critical test; I2; proof use at that strength. |
| Track A | Under total F the same laws for four families over ℕ, each embedded in the critical names in exactly one way (`four_common`) [Lean, audit 19]. Forms over all linear orders [Lean, Details]. | One construction for all four families, with maps in both directions (row 20). Pure patterns of order 2 cannot have these laws with arrows that preserve R₁ (`core_no_laws`) [Lean]; ptykes are not covered. |

## Active targets

Both stay active by decision 5. For blocked parts only name and row number stand here; state and settling condition are in Details.

| Target | State | Open | Settled by |
|---|---|---|---|
| **RANK**: locate the supremum of the ranks. For components 4, 6, 8 | R ≠ H, and H + ε₀ ≤ U ≤ R [Lean, `RoadRankADiagonal`]. Under a normal measure or I3, R is at most a countable ordinal D [Lean, Details]. | (W): blocked row 3. An upper bound for R without displays, or one with a notation; it needs a new idea. | such a bound; an upper bound meeting a lower-bound law would be the first exact rank calibration beyond C. For (W): Details. Not wanted: more attained ranks, one diagonal at a time |
| **WITNESSES**: does a least chart survive one real completion? For components 2, 3, 6, 12 | (R) is refuted under `Leveled` [Lean, commit `4424105`, definitions not audited, A-R2442–2444]. | (F): blocked rows 2 and 8. | Details |

## Queue

| Target | State | Open | Settled by |
|---|---|---|---|
| **CROSS-ROOT**: names for valid tapes of rank below H, from the tape alone (`MainQuestion`). For components 3 to 6 | Solved on the class `NamedC tabS`, which contains `OrdK` (`names_named`) [Lean]. One comparison is never wrong and halts exactly on the pairs `Comparable` (`compare_ranks`) [Lean]. First reading: `lanes/main/cross-root/START-HERE.md`. | All valid tapes below H. Blocked parts: rows 1, 7, 9, 10, 13–19; for row 10 and one part of row 9 another model reports a proof, not checked by us. Not blocked, for example: useful running times. Exact forms: `RoadCrossRootMainOpen`. | the map with its correctness proof, or a reduction showing that the comparison is not computable on valid inputs |
| **RECOVER**: which generated actions show the same patterns? For component 2 and point 2 of the test | On an action's own critical names all actions show the same patterns; on arbitrary points they do not [Lean, with hypotheses, Details]. | Blocked row 12. | Details |
| **ONE MEASURE (a)**: comparison of two levels L_δ[U], L_δ′[U′]. For components 1, 7, 11 | Proved for all limits δ (stage 3) if the iterates are well-founded, with stages of stages and agreement at a club of stages [Lean, second reader N:audit-late]; table in N:all-lengths. For all limits δ also collapses, and two critical points κ ≤ κ′ at lengths from κ⁺ of L[U], κ′⁺ of L[U′] on, with no condition on κ (`PlainMeas.two_kappas`) [Lean, second reader N:close-readings; N:low-all, N:close-a]. Final state on one page: N:close-a, section 6, with two corrections in N:close-readings. If V is normal at all levels and every set is in some L_d[V], Łoś's theorem for all formulas fails at some cardinals δ (`inner_fails`) [Lean, second reader N:audit-front]. | See the list below; nothing in the programme is known to need it. | answered; second reading done (N:close-readings); closing proposed on 24 December, the user decides. Answered: iterates along θ for all limits δ, if they are well-founded; two given measures at lengths from κ⁺ of L[U], κ′⁺ of L[U′] on. Not answered: shorter lengths, except in the cases named in the list |
| **ONE MEASURE (b)**: a finite calculus for the iterates with addition, or with membership | Addition: see stage 3. Membership between arbitrary sets is too much: undecidable for some list of three bounded formulas (`undecidable`) [Lean, audit 32]. | No unblocked next step is known. The earlier choice, the points κ_i with a fixed list of sets, gives no relation on the points beyond order (`same_truth`, `param_iff`). Other elements of the iterates: blocked row 22; sums with moving maps: blocked row 21. More open points, also on names of measures: Details, "3. One measure". | which patterns occur, comparison and recovery, with least copies scored by decision 3 |

**Open in ONE MEASURE (a)** (Details, "ONE MEASURE" and "3. One measure"):
- a short first level against a long second one: fails for κ = κ′ (`short_same_kappa`), holds for κ < κ′ if δ is a limit, δ′ ≥ κ′⁺ of L[U′], κ′ has a normal measure on all subsets and the iterate of length κ′ is well-founded (`short_to_measure`) [Lean, second reader N:close-readings; N:close-a]; open for other κ < κ′, by hand true if U is normal at κ⁺ of L[U]; two short levels on κ < κ′ that are not stages of the same V at some lengths (N:low-delta);
- a collapse with κ′ = κ, κ not a subset of the part X, d < κ⁺ of L[V′]: V and V′ agree if V is a normal measure on all subsets and X ∩ κ ∈ V (`large_part`) [Lean, second reader N:close-readings]; open in general (N:close-a);
- let U be a normal measure on all subsets of κ and μ the κ⁺ of L[U]. If μ has cofinality ω, some small level of length μ disagrees with U (`disagree_at_plus`) [Lean, second reader N:audit-late, N:agree-gap]. Open: μ < κ⁺ of uncountable cofinality; κ⁺ many such levels if μ < κ⁺;
- uniqueness for δ < κ⁺ when κ has no normal measure on all subsets; uniqueness of levels with definable elements without Łoś's theorem for all formulas (N:small-levels-3);
- a criterion for Łoś's theorem at cardinals δ that are the δ-th cardinal of L_δ[V] (N:card-los).

Well-foundedness of the iterates is a hypothesis in most of these theorems. For a normal measure on all subsets of κ it is proved (`wf_measure`) [Lean], and for V normal on κ at a limit δ ≥ κ⁺ of L[V], along all well-orders (`wf_long`) [Lean, `RoadCrossRootMainPlainLong`, not audited].

## Parked, open

Open questions with a written state. A new round needs a new idea; work that is under way is not stopped.

| Target | State | Settled by |
|---|---|---|
| **CLOSURE** on E and I. For components 3, 6, 9 | Open; blocked rows 4–6 (decision 1). | Details |
| **MIXED-MINIMA**. For component 3 | Open; blocked row 11. | Details |
| **FINITE PROOF**: a proof over RCA₀ that the canonical order of Mixed (base `epsStep 5`) has no infinite descent, from a WQO principle for terms. For components 5, 8, 10 | The paper proof covers the whole chain [hand, `lanes/main/agents-2026-12-23/finite-proof-second/PROOF.md`]; three readings found no wrong step, all by sessions of one model (decision 9 asks for an independent reader). The chain is also in Lean, without a formal system RCA₀ [Lean, `wo_of_tree_wqo_free`, with hypotheses, Details]; as a statement this says nothing new, only its proof does. In words: `lanes/main/mixed/EXPOSITION.md`, section 5. Models of RCA₀ are defined and the frame holds in them [Lean, audit C2, N:weak-base]; the larger part is open. | the weak-base derivation with coding and comparator total on their domain, or a countermodel separating the principles. No independence claim without a further reduction |

## Later, each behind a gate

| Target | State | Gate |
|---|---|---|
| **ALL ORDERS**: does a bare moving rank map prove Critical? | Partial results [Lean and source, Details]. | a consumer and a new structural argument |
| **TWO MEASURES**: a supported language for a two-step iteration of a coherent pair | Not started (decision 6). The written specification is there: `lanes/main/agents-2026-12-23/two-measures-spec/SPEC.md` [definitions from sources and by hand]; it recommends one trial theorem and then a new decision. | a further decision of the user; an agreed specification of coherence and of the comparison maps |
| **HIGHER ROWS**: order-three pairs outside the proved interval; additive base | Open. | a moving consumer, or the reopening condition of WALLS3 |
| **NAMES FORGOTTEN**: what must a named refinement keep when its names are forgotten? | Answered in general and for one measure without moving maps [Lean, audit C1, N:names-forgotten]; open for Mixed. | to be decided before a named success counts towards Mixed; touches blocked rows 1 and 11 |
| **TRACK A**: one construction with the same arrows and supports on all four families | See the stage table; in words: `lanes/main/track-a/EXPOSITION.md`. | `Limit.Exact`, blocked row 20 |
| **WILKEN-BRIDGE**: a translation between the native rows and Wilken's arithmetic | Known in part [as filed, Details]. | lowest priority (decision 4). First step: name source, target and the operation to be transported |

## Blocked for Opus 5.6 agents

`lanes/main/BLOCKED-OPUS56.md` has 22 rows. Read it before you take or give a target; add a row at every stop. Blocked closes nothing: every row was open when the work stopped, and other models may take it.
Rows: RANK (W) 3; WITNESSES (F) 2, 8; CLOSURE 4–6; CROSS-ROOT 1, 7, 9, 10, 13–19; MIXED-MINIMA 11; RECOVER 12; Track A `Limit.Exact` 20; one measure 21, 22.

## Pruned

The reason for each and what would reopen it: Details, "Pruned".
- Done: CONE (`B = O`), HEIGHT (`C = W`, `W = O`, `A = C`), DESCENT on the BO cone.
- Answered or met as posed: ALGEBRA, REALIZE (one process).
- At their stopping points: MEASURE, DOUBLETREE, COMPILER, COITERATE, PA-USE, WEAKBASE.
- Refuted, false or excluded: a single least unlabelled chart for every tape; "every mover is iterable" and "an iterable copy of every mover"; strict comparison of all Qi tapes inside R₂; "Mixed covers the valid tapes up to rank" and "R = H".
- No consumer: the last row of the table in Details.

The row with the user's decisions, word for word:

| Pruned | Why | Reopens if |
|---|---|---|
| **Standing user decisions.** The SHELVED block (ZFC rank existence, G35(a,b), G38, weaker rank hypotheses); WALLS3 parked (2026-12-18); `A = C` demoted (2026-12-18, since proved) | user decisions | the user asks, or the stated reopening condition is met (WALLS3: a description of pure R₃ on `[T·ω^ω, coreBoundN 3)`) |

## Decisions of the user, 23 December 2026

Asked with the page `lanes/main/agents-2026-12-23/decisions/DECISIONS.md`; answered about 14:08 CST. For 1 to 3 the user left the choice to us: "whatever makes the overall programme stronger". What we chose:

1. **CLOSURE.** Both lines had their last round and stay open questions with a written residual. No further round without a new idea. Work that another model already has under way on one of them is not stopped by this.
2. **Mixed is the first benchmark level**, reported separately from unrestricted tapes. "Finished" is withheld until it passes the whole test in "Where this is going", not only least copies, a recovery theorem and a weak-base result.
3. **Two scores for least copies:** the unlabelled calculus reports the finite set of minimal charts; the named calculus keeps Carlson-style leastness. A finite set of minima does not count as passing the unique-least-copy test. The same holds for one measure with moving maps (stage 3).

Answered by the user:

4. **WILKEN-BRIDGE:** lowest priority, not closed. To be taken up when there is nothing else to formalize.
5. **Order of RANK and WITNESSES:** left open by the user. Both stay on the Active list. That a target is blocked for Opus 5.6 agents does not take it off the list, because the user may give it to another agent.
6. **Inner models:** yes, as recommended: the work on one measure goes on. Two measures are not started; a written specification would come first, then a new decision.

Decided by the user at about 17:20 CST, on the advice of Astra (`lanes/astra/R-open-questions-2/REPLY.md`), which we recommended:

7. **What counts as finished.** `Level.Passes` stays as it is. The two conditions `Level.Types` (every nonempty finite set of points is a copy of a pattern that determines its copies) and `Level.Few` (finitely many kinds for each size) are reported beside the score. A level counts as finished only with both of them, **or** with a representation theorem for an independently specified calculus of finite closed structures: closure defined from the intended structure, a proof that the calculus represents all its finite closed diagrams with the intended copies, and a theorem saying what restriction to arbitrary finite observations preserves. The closure and the embeddings need a justification of their own, fixed beforehand; lying in some larger copy is not enough. Decision 3 stays: a finite list of minima earns the second score only. Comparison under iteration where applicable, strength bounds from both sides and use in a proof stay separate requirements.
8. **When to change course:** the rule in the next section.
9. **FINITE PROOF:** a proof in Lean is the ideal and stays the goal; for continuing the work the paper proof over RCA₀, graded [hand], is enough (user: "a lean proof is ideal, but for continuing the work, I guess the paper proof is ok"). So other targets may build on the paper proof, always with its grade, and the formal proof stays open. The paper proof is complete only when a reader independent of the proof has reconstructed every arrow on the number codes (totality of parser and comparator, legality, L1 and L2, the normal-form identities, the induction formulas, sequence comprehension) and recorded a verdict for each. On acceptance it gives two relative bounds for the covering principle; exact strength, reversals, independence, and the completion of Mixed stay open.

## When to change course

Candidate A (Qi's tapes and what is built on them, `I1-PROGRAMME.md`, section 2; not stage 3) keeps its priority while it advances the programme. Progress counts only when it supplies a named programme need or materially narrows its stated settling condition. A failed prediction is informative and no reason to leave.

**The rule (user, 23 December, decision 8; it replaces the earlier rule and our proposal of the same day):** At a roadmap review, if every current Candidate A route to a named programme need is settled without supplying it, or parked with a written residual and no new proposed attack, report the impasse to the user. Compare available alternatives by the obstruction each demonstrably removes. Recommend a change of priority only on that evidence, and only to a candidate with a proved representation theorem addressing a named obstruction. A restriction on one model never counts as exhaustion of a route. The user decides.

## Open questions to the user

**Still to be asked** (as questions with one-word answers: `lanes/main/agents-2026-12-23/impasse-review/REVIEW.md`, section 5): whether ONE MEASURE (a) is closed; whether the search for new levels on one measure ends; which blocked row another model takes first; whether the closure of `rep S` meets decision 7; whether work on two measures starts: not at all (recommended by the review: it removes no named obstruction), with one trial theorem (recommended by the specification), or up to comparison (`lanes/main/agents-2026-12-23/two-measures-spec/SPEC.md`, section 6); whether decision 7 gets a condition for levels with moving maps: some copy is not forced by a finite pattern without maps (`Own`). `mmp` fails it, the levels of movers and `named-mover` (rule not the identity, along α > ω^ω) meet it, and a trivial level can meet it too (N:content-test, section 4); the made-up level `blk`, whose map is only a colour, passes the five parts with `Types` and `Few`, so it meets requirement 6; requirements 4 and 5 are separate, and nothing is claimed about them for `blk`; whether a separate Lean project with the library `revmat` (Lean 4.36.0) may be set up for the proof about RCA₀ (`lanes/main/agents-2026-12-23/weak-base/NOTE.md`; less urgent since N:finite-models builds the base without it); whether Astra should read `PROOF.md` as an outside check.
