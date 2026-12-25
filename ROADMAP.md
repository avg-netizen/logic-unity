# Roadmap to the full I-1 programme

State of 24 December 2026, 16:30 CST. This file says which goals are worked on, what is missing and what is done. It is the short version. The long one, with all hypotheses and names, is [`ROADMAP-DETAILS.md`](ROADMAP-DETAILS.md), under the same headings; the version of this file before it was shortened is `lanes/main/agents-2026-12-23/roadmap-read/ROADMAP-before.md`. New results go to the long one first; here a row changes only if its answer changes.

**How to read it.** *Details* means the same heading in `ROADMAP-DETAILS.md`. `N:x` means `lanes/main/agents-2026-12-23/x/NOTE.md`. Notation (C, U, R, H, D, S, K, total F, …): Details, "Notation". "Row n" is a row of `lanes/main/BLOCKED-OPUS56.md`.
**Grades:** [Lean] filed with a passing check · [lane] checked in a lane file, not filed as a module · [source] read in a paper · [hand] argument, not formalized · [conj] conjecture · [computation] result of a program, not proved. *Second reader*: another session read the statements, usually of the same model. *Not audited*: no second reader.
**Results by Gemini and Antigravity:** where one is cited below and no other reader is named, it has been built, but nobody is recorded as having checked what its statement says; read it as "reported". New results by Gemini are not entered here before a check; they stand in [`lanes/main/PROVISIONAL-GEMINI.md`](lanes/main/PROVISIONAL-GEMINI.md).
**In words, for a reader from outside:** `lanes/main/mixed/EXPOSITION.md` (Mixed and its finite proof), `lanes/main/weak-base/EXPOSITION.md` (everything over RCA₀), `lanes/main/stage-3/EXPOSITION.md` (one measure), `lanes/main/track-a/EXPOSITION.md`, `lanes/main/cross-root/EXPOSITION.md`.
**Other records.** Where each proof stands: `lanes/main/cross-root/LOG.md` for CROSS-ROOT, stage 3 and Track A, `lanes/main/full-i1-2026-12-20/PROGRESS.md` for the rest. Who holds a target: `_Inbox/gemini/logic-unity/claims/`; file a claim before you start and release it when you stop. The user's priority and method (`I1-PROGRAMME.md`, "Priority") and the user's decisions stand above all of these.

## Rule for targets

Keep a target only for a named need that nothing already meets. "Open" is not a reason. To add one, state the claim, the component of `I1-PROGRAMME.md` (section 4) that needs it, what settles it either way, and what uses the result. When a need is met, move the target to "Pruned" in the same commit, and keep its results.

## Where this is going

I-1 asks for a finite calculus of embedding patterns that mirrors the large-cardinal hierarchy and can be used in proof theory. The model is Carlson's calculus of order two. It has four parts: which finite patterns occur, unique pointwise-least copies, a computable comparison of names, and agreement between different hierarchies on the patterns they share [source: Carlson 2009, 2011; Details]. The next step he named are structures "with embeddings which move ordinals" [source: 2001, §13].

**What is not proved.**
- **No level is finished** (stage 0 is a control case without moving maps and is not counted). With the copies that are meant (seeds that fit the movers, dyadic charts), no level whose patterns contain moving maps passes the whole test.
- For Mixed, the benchmark level, least copies and recovery on arbitrary points are open (rows 11 and 12).
- For one measure, the patterns so far (points of the iterates with their order, sums and maps of the indices) say nothing about the measure, and no proof is known that needs one of these calculi.
- Strength bounds from both sides are missing for each of these levels (for the names of `clos` alone they are known: Details).

**When is a level finished?** It needs all of these:
1. a recursive finite calculus with those four results, hypotheses stated;
2. a theorem saying which embeddings the patterns recover;
3. comparison under iteration, where that applies;
4. strength bounds from both sides;
5. a use in an actual proof;
6. by decision 7: `Level.Types` and `Level.Few`, or a representation theorem for an independently specified calculus of finite closed structures (full text below).

Track A also needs one construction that yields its four families and carries a theorem between them.

Points 1 and 2 are one definition, `Level.Passes`, with five parts [Lean, `RoadCrossRootMainBench`, audit 26]. It does not judge the choice of patterns: with constants as patterns, empty examples pass it (`tag_passes`) [lane, N:audit-26]. Points 3 to 5 are not in the definition. The table shows points 1, 2 and 6 only. All entries are [Lean] with a second reader, if nothing else is said.

| Level | Five parts of `Passes` | Decision 7 | Pointer |
|---|---|---|---|
| Mixed, charts as copies | least copies open: MIXED-MINIMA, blocked row 11 | not reached | Details |
| Order with moving maps, all patterns | no: least copies fail along every infinite order (`oneMover_not_passes`). The second score of decision 3 holds along every infinite ordinal (`movers_front_all`) | no | N:movers-front |
| Order with moving maps, class `closedMovers` | yes, along all infinite ordinals (`closedMovers_passes`) | no: `Types` fails, and its condition is no closure of sets | N:mover-rep |
| `mrp`: order and two relations defined from moving maps, not the maps themselves | yes, for all ordinals (`mrp_passes`) | representation theorem `mrp_rep`. Its content is that of weak orders. Its closure is one of several natural ones; which one is right is a matter of judgement | N:mover-rep |
| `mmp`: the same with the maps in the patterns | yes (`mmp_passes`) | representation theorem `mmp_rep`. But the maps are only labels: they add no condition on the copies (`mmp_expand`). Whether the level counts is a question to the user | N:mover-maps |
| `nmv`: `mrp` with first point 0 and one named map S of the indices, which moves the exponents of normal forms by a strictly increasing rule h and puts a fixed β < ω^ω in front, for example ω·ξ or β + ξ | yes iff h is computable (`nmv_passes_iff`) | not yet: `Types` fails, no representation theorem is proved, and the patterns cannot say that a point is not a value of S | N:named-mover |
| `rep S`: the same, and the patterns also say which points are values of S; S = β + ξ (every ordinal β) or ω·ξ | yes (`add_passes`, `mul_passes`) | representation theorem `closed_rep`. The reason for its closure was found after the definition and contains a choice; a closure made with the maps that respect S failed for ω·ξ (`no_calculus`). Whether this meets decision 7 is for the user to judge | N:named-rep, N:rep-complete |
| `clos`: one measure, finite closed sets with order, sums and marks; no moving maps | yes, along all well-orders (`clos_passes`) | representation theorem `clos_rep` | N:closed-sets |
| One measure, order; patterns are lists of names | yes, for the points with a name (`order_passes`) [Lean] | no | N:benchmark-test |
| Stage 0, language without zero and sum | yes (`zero_passes`) [Lean] | both conditions | N:test-content |

**How far such levels can go.**
- *The measure.* What is defined from the points κ_x of the iterates, their order and the maps given by increasing maps of the indices is a statement about the indices, the same for all κ, δ and V (`points_only`). Bounded formulas with parameters from L_δ[V] give no further relation on the points (`same_truth`), though which of them hold depends on V (`param_iff`) [Lean, second reader N:stage-3-final, N:audit-combined-6]. So no further level on the points alone is planned. Not covered: other elements of the iterates, unbounded formulas, κ_x compared with x, maps between iterates that do not come from the indices, several measures.
- *The ordinals.* With one general step, repeated from order alone, one gets the hereditary Cantor normal forms below ε₀ and nothing else (`tower_names`, `tower_all`) [Lean, second reader N:close-readings; N:exponent-lift]; no further level of this kind is started. This bounds that line, not everything that order and movers can define: no stage sees y = ω^x, or the relations ≤₁ and ≤₂ of stage 0 (`not_steps_pow`, `one_not_steps`, `two_not_steps`), and with constants the step has higher starts (`any_ceiling`).
- *What RCA₀ proves*, for names of points, without measure or iterates [Lean, second readers; tables: `lanes/main/weak-base/EXPOSITION.md`, sections 3 and 4]. For `clos` the calculus is derivable: representation, occurrence, least copies, comparison, agreement, recovery. For `rep S` with ω·ξ representation, occurrence, least copies, comparison and recovery are derivable, if the worlds are ω^(ω + Y). For β + ξ representation and recovery are, while two statements on all β together are equivalent to more: "each closed tuple has a least copy" to BΣ⁰₂, "for each world one set compares all least copies" to IΣ⁰₂. *Derivable* means that a derivation exists; none is written down.

Other calculi, among them products and sets of all patterns: Details, "3. One measure".

### Stages

The stages organize work. They are not a chain of implications or of consistency strengths. The theorem behind each entry of "Has", with its hypotheses: N:stages (for results up to 12:15 on 23 December, not for 2a), later ones in Details.

| Stage | Lacks | Has |
|---|---|---|
| 0. Pure R₂ | Nothing as a control case. | The four benchmark results, without zero and sum; the height C identified independently; a primitive recursive well-order of type C; cut-elimination heights and a consistency reversal in the ambient logic [Lean, N:stages]. |
| 0+. Higher rows, arithmetic | Global recognition and comparison. WALLS3 is parked. | Partial order-three comparison, signed positions, WQO criteria on height ideals [Lean, with hypotheses, N:stages]. |
| 2a. Native E and I | CLOSURE (blocked rows 4–6, 26); signed occurrence; least copies; effective comparison; rank calibration. | Joint rows, completion, invariance, countable cores; positive closure on I (A-R2312) [as filed, Details]. |
| 2b. Recursive Mixed | MIXED-MINIMA (rows 11, 30); RECOVER (rows 12, 24); for the weak-base result only the independent reader, see FINITE PROOF; strength bounds from both sides (from below there are only implications over RCA₀: if the canonical codes have no descending sequence, neither have the notations below φ(1,0,0,0), and neither the usual Peano arithmetic nor its extension by set variables, with comprehension for formulas without quantifiers over sets, derives a contradiction; `nd_phi_prv`, `nd_pa_prv`, `nd_u2_prv` [Lean, second readers N:audit-combined-30, N:reader-1, N:read-gentzen-sets]; the same with transfinite induction for all formulas along each fixed notation below φ(1,0,0,0) added: `nd_ut_prv` [Lean, no second reader yet], N:ti-sentence; and with transfinite induction up to each fixed sum of the comparator, in which the canonical codes embed with their order: `nd_tc_prv`, `Ras.Hil.nd_uc_prv` [Lean, no second reader yet], N:ti-codes); comparison under iteration beyond critical names (N:mixed-iteration). Valid tapes attain ranks that no Mixed tape has, H among them [Lean, `RoadRankADiagonal`]. | From the raw tape: recognition, exact comparison, and a canonical tape, a shortest Mixed tape of its rank over the same base; all three with a polynomial bound on the counted steps, for ε and each base without a row that begins with 0,1,2,3 [Lean, second reader N:audit-combined-8, N:audit-combined-14]. A chain name for the exact rank; a translator that runs; base change; the least chart of the stem [Lean, with hypotheses, N:stages]. A structural WQO on the terms, on canonical tapes also as a map of rows [Lean, second reader N:audit-combined-13]. Cut elimination for Carlson's infinitary propositional calculus with canonical tapes as ranks (A-R2313) [Lean, second reader N:check-gemini-2]; it uses only their order. |
| 2c. Unrestricted Qi tapes | CROSS-ROOT; a WQO monotone for the rank beyond the class `OrdE`; an upper bound for R that uses the tapes, without a measure or I3, or with a notation (the general one, by computable well-orders, follows from `rank_lt_literal_type`). Under total F some valid tape has no least unlabelled chart [Lean, `Counter.no_least`]. | Validity decidable; ranks for all valid tapes under I3 or a normal measure; comparison under one root that passes a test; names on `CompositeInput`; under total F the list of all minimal charts [Lean, with hypotheses, N:stages]. |
| 3. One measure: levels L_δ[V] | The gaps under ONE MEASURE; several measures; strength from both sides. | For every limit δ > κ, well-founded iterates of L_δ[V] are levels again, and two of the same length θ, θ regular, uncountable and above δ and δ′, are comparable (`limit_compare_theta`) [Lean, second reader N:audit-late, N:all-lengths]. From κ⁺ on, κ determines the levels and the measure on them (`unique_plus`) [Lean]; below κ⁺ not for all δ, if κ has a normal measure on all its subsets [Lean, second reader N:audit-disagree; N:disagree-mixed]. |
| 3. One measure: calculi | A calculus that says something about the measure itself; blocked rows 21, 22, 29. A use in a proof: the best candidate, a partition property of ordinals, has a direct proof from normal forms (`ramsey_ord`) [Lean, second reader N:audit-combined-21; N:use-in-proof]. For moving maps, strength. | The levels in the table above. For closed sets with sums also a finite list of axioms for the patterns (`ax_iff`) [Lean, audit C1], and the whole calculus for names over RCA₀. |
| 4. Strong, Woodin, supercompact | Everything. | Admission ideas only. |
| 5. I3 and I2 | Recognition of abstract data; the strength of the critical test; I2; proof use at that strength. | About I3 only: moving elementary maps of a limit rank with Laver's laws, total F, ranks for all valid patterns, membership iterations and their comparison, factorization of movers [Lean, with hypotheses, N:stages]. |
| Track A | One construction for all four families, with maps in both directions (rows 20, 28). Pure patterns of order 2 cannot have these laws with arrows that preserve R₁ (`core_no_laws`) [Lean]; ptykes are not covered. | Under total F the same laws for four families over ℕ, each embedded in the critical names in exactly one way (`four_common`) [Lean, audit 19]. Forms over all linear orders [Lean, Details]. |

## Active targets

Each open main target on half a page, for readers who do not know the project: [`lanes/main/OPEN-TARGETS.md`](lanes/main/OPEN-TARGETS.md) (24 December; second reader for the version of 14:17, N:read-open-targets).

Both stay active by decision 5. For blocked parts only name and row number stand here; state and settling condition are in Details.

| Target | Open | State | Settled by |
|---|---|---|---|
| **RANK**: locate the supremum of the ranks. For components 4, 6, 8 | (W), whether tapes with short rows reach all large ranks: blocked rows 3, 31; the first open width is 5. An upper bound for R without displays that uses more than the computability of the calls, or one with a notation; it needs a new idea. | R ≠ H, and H + ε₀ ≤ U ≤ R [Lean, `RoadRankADiagonal`]. Under a normal measure or I3, R is at most a countable ordinal D [Lean, Details]. At width 5 the supremum is at least s·ω + ω, s the supremum for one sequence of tapes (`five_double`) [Lean, N:three-left, no second reader yet]. | such a bound; an upper bound meeting a lower-bound law would be the first exact rank calibration beyond C. For (W): Details. Not wanted: more attained ranks, one diagonal at a time |
| **WITNESSES**: does a minimal chart survive one real completion? For components 2, 3, 6, 12 | (F): blocked rows 2, 8, 27. In the one family that is studied further, the first open case is n = 4d (OPEN-TARGETS, section 2). | (R) is refuted under `Leveled`: a minimal chart of a completion can project to one that is not minimal; for least charts this cannot happen [Lean, commit `4424105`, A-R2442–2444; definitions read by N:witness-read; the second part is `DotWitnessReverseLeast.target_least_projects_least`]. | Details |

## Queue

| Target | Open | State | Settled by |
|---|---|---|---|
| **CROSS-ROOT**: names for valid tapes of rank below H, from the tape alone (`MainQuestion`). For components 3 to 6 | All valid tapes below H; the classes `OrdC`, `OrdA`, `OrdB`, `OrdE`. Blocked rows 1, 7, 9, 10, 13–19, 25, 32. | *Solved* on `NamedC tabS`, which contains `OrdK` (`names_named`), and on `NamedC tabTrans`: products and powers over blocks for all epsilon numbers below φ(ω,φ(ω,0)) (`names_tabTrans`, by Gemini) [Lean, second readers N:read-names, N:integrate-gemini-4]. *One question* for `OrdC`, `OrdA` and `OrdB` (`namesA_iff_namesC`, `namesB_iff_namesC`); a computable table of blocks from φ(ω,φ(ω,0)) on and below C would settle it (`namesC_of_phiOmTop_gap`, by Gemini, same reader). For `OrdE` certain epsilon steps on names are needed as well (`ordE_iff`); one table settles all of them if its blocks also carry a copy of themselves in the cone (`ordE_of_startTab`, no second reader yet), and once `NamesC` is known the existence of such blocks is enough (`ordE_of_gap`). *`MainQuestion`* holds iff some program compares all valid tapes below H (`mainQuestion_iff_comparesOn`, by Gemini, second reader N:check-gemini-1), and iff one step at the limit tapes has a program (`mainQuestion_iff_limitStep`) [Lean; where no reader is named, none yet]. All classes and limits: `lanes/main/cross-root/STATE.md`; in short: OPEN-TARGETS, section 5. | the map with its correctness proof, or a reduction showing that no program compares all valid tapes of rank below H |
| **RECOVER**: which generated actions show the same patterns? For component 2 and point 2 of the test | Two points from n = 6 on; three or more points. Blocked rows 12, 24. | On an action's own critical names all actions show the same patterns; on arbitrary points this fails for actions in general [Lean, with hypotheses, Details]. Any two movers of limit ranks agree on one point (`one_invariant`) [Lean, second reader N:read-4]. On two points they agree for patterns with one word and for patterns in which no word sends one point to the other; the rest is equivalent to equal finite tables for all n, true for n ≤ 5 (`two_recover_iff_from_six`) [Lean, by Gemini, second reader N:integrate-gemini-3]. | Details |
| **ONE MEASURE (a)**: comparison of two levels L_δ[U], L_δ′[U′]. For components 1, 7, 11 | The list below; nothing in the programme is known to need it. | Proved for all limits δ: two iterates along one θ, if they are well-founded (stage 3), and two given measures on κ ≤ κ′ at lengths from κ⁺ of L[U], κ′⁺ of L[U′] on (`PlainMeas.two_kappas`) [Lean, second readers N:audit-late, N:close-readings]. Final state on one page: N:close-a, section 6, with two corrections in N:close-readings. | closing proposed on 24 December, the user decides |
| **ONE MEASURE (b)**: a finite calculus for the iterates with addition, or with membership | Sums with two moving maps, and a level: blocked rows 21, 29. Other elements of the iterates: blocked row 22. No unblocked next step is known. More open points, also on names of measures: Details, "3. One measure". | *Addition:* see stage 3. *Sums with moving maps:* with three or more no program decides which patterns occur along ω (`compile3_iff_nat`, by Gemini, second reader N:integrate-gemini-2; the last steps by hand, with the MRDP theorem quoted); with one map a program does (by hand, N:measure-small-class, second reading by Gemini). *Membership* between arbitrary sets is too much: undecidable for some list of three bounded formulas (`undecidable`) [Lean, audit 32]. *Points with a fixed list of sets*, the earlier choice: no relation on the points beyond order. | which patterns occur, comparison and recovery, with least copies scored by decision 3 |

**Free targets of 24 December** (named need, not blocked; claim, settling condition and use: N:next-needs, N:next-needs-2, N:next-needs-3). Names, hypotheses and readers of what is done: Details, "Calibration", and `lanes/main/weak-base/EXPOSITION.md`.

| Target | State |
|---|---|
| 1. From the canonical codes down to notations | done: below ε₀, Γ₀ and φ(1,0,0,0) (`nd_eps_prv`, `nd_gam_prv`, `nd_phi_prv`) |
| 2. The same for a system of arithmetic | done over RCA₀: no descent of the codes excludes a contradiction in PAT, in the usual Peano arithmetic, and in its extension by set variables (`nd_pat_prv`, `nd_pa_prv`, `nd_u2_prv`); also with transfinite induction for all formulas along each fixed notation below φ(1,0,0,0) (`nd_ut_prv`, N:ti-sentence); the ω-jump is not contained. **The system with this transfinite induction does not derive the well-order of the canonical codes**, though it derives the well-order below each fixed notation (`tix_nd`, `tix_each`) [Lean, no second reader yet; N:godel-ti]. **The same for the full order of the canonical codes**: no descent of the codes excludes a contradiction in the coded system with transfinite induction up to each fixed sum of the comparator (`nd_tc_prv`); finitely many clauses determine the order there (`sat_iff_lt`). ACA₀ with induction for all formulas and transfinite induction for all formulas along each fixed canonical code derives that no sequence of codes below a fixed code descends, for each fixed code, and does not derive that no sequence of canonical codes descends (`tdx_all`) [Lean, no second reader yet; N:ti-codes]. Not shown: the passage from the sums to the code strings inside the coded system, for all its formulas and codes at once |
| 3. Comparison under iteration for Mixed | done on critical names, if each stage uses its own embeddings; whether that meets the requirement is for the user to judge (N:mixed-iteration) |
| 4. What decision 7 asks of Mixed | done as far as row 11: charts meet `Few` and not `Types`; a definition of closed sets is proposed for valid tapes, not for Mixed, and its representation theorem is open; whether its reason meets decision 7 is for the user to judge (N:mixed-closed; N:audit-closed, section 5) |
| 5. A second reader for A-R2442 to A-R2444 | done (N:witness-read) |
| 6. A finite form of the covering principle | done: true on ℕ, and over RCA₀ it excludes a contradiction in Peano arithmetic (`flmArSent_nat`, `flmAr_paAr_prv`); no bound for n |
| 7. The case of Kruskal's theorem behind the covering | done for all recognized tapes (`cov_nt_prv`); for the canonical codes alone the covering is equivalent over RCA₀ to the well-order of a system M_ℓ of notations [hand, tested by program; not in Lean, no second reader yet; N:cover-order]; it gives Kruskal's theorem `foSent` for all terms over c, g, h, f (`covc_fo_prv`), and ACA₀ does not derive the converse, nor foSent ⟹ KT(Σ) (`MSepG.msep`, `MSepG.msep_kt`) [Lean, no hypothesis left; no second reader yet; N:cover-order, N:separation-cover], for ACA₀ with induction for all formulas not shown; over RCA₀ `foSent`, `swSent` and the well-order of a system M of notations are equivalent (`fo_mo_iff_prv`, `sw_mo_iff_prv`) [Lean, no second reader yet; N:swap-order]; it is not `gfSent`: ACA₀ does not derive gfSent ⟹ swSent, nor gfSent ⟹ KT(Σ) (`SepG.sep`, `SepG.sep_kt`) [Lean, no hypothesis left; no second reader yet; N:next-epsilon, N:separation-lean; before, from a theorem of Walsh and Gödel's second theorem, quoted]; for ACA₀ with induction for all formulas not shown |
| 8. The case behind the well-order of the canonical codes | done: exactly `gfSent`; RCA₀ derives gfSent ⟺ ndSent (`gf_nd_iff_prv`) [Lean, no second reader yet; N:wo-kruskal, N:wo-kruskal-back] |
| 9. The finite form and the system with set variables | done: over RCA₀ the finite form with k + i rows excludes a contradiction in that system too (`flmAr_u2_prv`; N:finite-sets); the same with terms in place of tapes, over a constant and symbols with one and three places (`ftm_u2_prv`; N:finite-terms), and for Peano arithmetic with one constant and one symbol with three places (`ftc_pa_prv`), an implication that Peano arithmetic derives itself (`ftc_pa_pax`, no second reader; N:finite-unprovable). **Neither Peano arithmetic nor ACA₀ derives these finite forms** (`finite_unprov` [Lean, second reader N:read-unprovable], by Gödel's second theorem for the coded system PAT, `condPA`; N:godel-conditions, N:godel-d3); nor "the usual Peano arithmetic, on codes, does not derive ⊥" (`pa_con_unprov`). 21 principles of this track, from Kruskal's theorem to the finite forms, are not derivable in ACA₀ but in Π¹₁-CA₀ (`between`) [Lean, no second reader yet; N:unprovable-rest]. **Nor does ACA₀ with induction for all formulas** derive the one for tapes or the one for terms over a constant and symbols with one and three places (`sox_finite` [Lean, second reader N:read-unprovable], with the coded system S with set terms, `condS`; N:godel-sets). Nor does it derive `u2Sent`, the consistency of the usual system with set variables on codes, which is equivalent over RCA₀ to that of S (`sox_u2`, `u2_s_iff_prv`) [Lean, no second reader yet; N:sets-usual]. The two finite forms compared: the one for tapes implies the one for terms, and the one for terms is equivalent over RCA₀ to a finite form for descents of canonical codes, all with the bound k + i (`flm_ftm_prv`, `ftm_fnd_iff_prv`) [Lean, no second reader yet; N:finite-equivalence]; from terms to tapes: open. More than freedom from contradiction: RCA₀ derives from the form for terms that each sentence ∃x θ, θ bounded, that is derivable in the coded Peano arithmetic PAT is true, also with a parameter (`fnd_sound`, `fnd_rfn`) [Lean, no second reader yet; N:finite-strength]. **The same one step up**, for ACA₀ with induction for all formulas and transfinite induction along each fixed notation below φ(1,0,0,0): this theory does not derive the finite forms for terms, for descents of codes, for tapes (`tix_finite`), and RCA₀ derives from each of them that its coded system S + TI has no contradiction, from the first two also that the sentences ∃x θ derivable there are true (`ftm_ti_prv`, `Ram.Tib.fnd_rfn`) [Lean, no second reader yet; N:ti-bounds, N:godel-ti]. The expected exact strength is 1-consistency of ACA₀ with "the codes below c are a well-order" for each code c; not in Lean |

For least copies of Mixed the condition of decision 8 is met: an impasse, to be reported to the user; no alternative qualifies for a change of priority. Lines that end because no need is left in them: N:next-needs, section 3.

**Open in ONE MEASURE (a)** (exact forms and the cases that are proved: Details, "ONE MEASURE" and "3. One measure"):
- well-foundedness of the iterates is a hypothesis in most of these theorems; proved for a normal measure on all subsets of κ, and for V normal on κ at a limit δ ≥ κ⁺ of L[V] (`wf_measure`, `wf_long`) [Lean, second reader N:close-readings, N:audit-combined-6];
- a short first level against a long second one, for κ < κ′. The iterate is a level of U′ if κ′ is regular and uncountable, the iterate is well-founded and some κ₀ < κ′ has a measure U₀ normal at κ₀⁺ of L[U₀] (`short_below`); other cases: Details. Open is exactly `ShortRest`: no such κ₀, no normal measure on all subsets of κ′, and the short level not in L[U′] [Lean, N:short-below, no second reader yet]. For κ = κ′ it can fail (`short_same_kappa`);
- two short levels on κ < κ′ that are not stages of the same V at some lengths;
- a collapse with κ′ = κ of a part X that does not contain κ: whether V and V′ agree below κ⁺ of L[V′], except in one case (`large_part`);
- small levels that disagree with a normal measure U, for μ = κ⁺ of L[U]: at length μ, if μ < κ⁺ has uncountable cofinality; and κ⁺ many, if μ < κ⁺;
- uniqueness for δ < κ⁺ when κ has no normal measure on all subsets; uniqueness of levels with definable elements without Łoś's theorem for all formulas (N:small-levels-3);
- a criterion for Łoś's theorem at cardinals δ that are the δ-th cardinal of L_δ[V] (N:card-los).

## Parked, open

Open questions with a written state. A new round needs a new idea; work that is under way is not stopped.

| Target | State | Settled by |
|---|---|---|
| **CLOSURE** on E and I. For components 3, 6, 9 | Open; blocked rows 4–6, 26 (decision 1). On I an exact condition for S = K at a last cut, S a positive core (`posCore_lastCut_eq_iff_kept`, by Gemini, second reader N:integrate-gemini-3). On E it is enough that walls come arbitrarily close to S_E (`stageOne_eq_coreLimit_of_cofinal_walls`, second reader N:read-two-pins); they are known below ε₀·ω^ω (`GeminiClosureEWallTower`, second reader N:integrate-gemini-4) [Lean]. | Details |
| **MIXED-MINIMA**. For component 3 | Open; blocked rows 11, 30. The shortest Mixed tape has a least chart iff five statements on the tables hold; none is decided (`seed_criterion`) [Lean, N:seed-criterion, no second reader yet]. | Details |
| **FINITE PROOF**: a proof over RCA₀ that the canonical order of Mixed has no infinite descent, from KT(Σ), a case of Kruskal's theorem for terms. For components 5, 8, 10 | **Missing:** an independent reader (decision 9; all readers so far were sessions of one model); which case of Kruskal's theorem the covering of the canonical codes needs (free target 7; for their well-order it is `gfSent`, `gf_nd_iff_prv`); the strength of KT(Σ), with one upper bound, Π¹₁-CA₀ (`pi1_kt`) [Lean, second reader N:kruskal-above-read]; a derivation that is written down. **Done:** RCA₀ derives that the canonical codes are linearly ordered and that KT(Σ) makes them a well-order (`rca_main`) [Lean, second reader N:audit-final], also over every base step whose number of rows is constant and not 0 (`kt_stp0WO_prv`) [Lean, by Gemini, second reader N:integrate-gemini-1]; `gfSent` is enough for this and for the consequences on arithmetic (`gf_stp0WO_prv`, `gf_pa_prv`, `gf_u2_prv`), and Π¹₁-CA₀ derives it (`pi1_gf`) [Lean, no second reader yet; N:gf-everywhere]. The paper proof covers the whole chain [hand, three readings without a wrong step, `lanes/main/agents-2026-12-23/finite-proof-second/PROOF.md`]. For the independent reader: a shorter text with instructions [hand, N:finite-paper; read once by a session of the same model, N:paper-read], and the list of definitions in N:audit-final, section 4. | met by `kt_cod_prv` and `lin_prv`; the paper proof still needs its independent reader (decision 9). No independence claim without a further reduction |

## Later, each behind a gate

| Target | State | Gate |
|---|---|---|
| **ALL ORDERS**: does a bare moving rank map prove Critical? | Partial results [Lean and source, Details]. | a consumer and a new structural argument |
| **TWO MEASURES**: a supported language for a two-step iteration of a coherent pair | Not started (decision 6). The written specification is there: `lanes/main/agents-2026-12-23/two-measures-spec/SPEC.md` [definitions from sources and by hand]; it recommends one trial theorem and then a new decision. | a further decision of the user; an agreed specification of coherence and of the comparison maps |
| **HIGHER ROWS**: order-three pairs outside the proved interval; additive base | Open. | a moving consumer, or the reopening condition of WALLS3 |
| **NAMES FORGOTTEN**: what must a named refinement keep when its names are forgotten? | Answered in general and for one measure without moving maps [Lean, audit C1, N:names-forgotten]; open for Mixed. | to be decided before a named success counts towards Mixed; touches blocked rows 1 and 11 |
| **TRACK A**: one construction with the same arrows and supports on all four families | See the stage table; in words: `lanes/main/track-a/EXPOSITION.md`. | `Limit.Exact`, blocked rows 20, 28 |
| **WILKEN-BRIDGE**: a translation between the native rows and Wilken's arithmetic | Known in part [as filed, Details]. | lowest priority (decision 4). Source, target and operation are named, no use was found (N:wilken-scope). Agreement at all indices below SVO is proved in Lean (N:wilken-svo; second reader N:audit-wilken) |

## Blocked for Opus 5.6 agents

`lanes/main/BLOCKED-OPUS56.md` has 32 rows (24 December). Read it before you take or give a target; add a row at every stop. A stop says nothing about the mathematics.
Rows: RANK (W) 3, 31; WITNESSES (F) 2, 8, 27; CLOSURE 4–6, 26; CROSS-ROOT 1, 7, 9, 10, 13–19, 25, 32; MIXED-MINIMA 11, 30; RECOVER 12, 24; Track A `Limit.Exact` 20, 28; one measure 21, 22, 29; base steps of Mixed tapes, whether the condition on the first row is needed, 23 (answered: no).
- *Closed for our Opus 5.6 agents:* the trials of 24 December on small parts were stopped on rows 1, 2, 3, 5, 8, 11, 12, 13, 20 and 21 (stops 24 to 32). Nothing further of these rows is taken up by them, except two trials on row 1 that the user allowed at 16:22 (`idle-rows`, `jump-on-names`).
- *Open for everybody else:* other models and people may take every open part of every row. Where to start: `lanes/main/agents-2026-12-23/handover/HANDOVER.md` and the last column of the list.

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
9. **FINITE PROOF:** a proof in Lean is the ideal and stays the goal; for continuing the work the paper proof over RCA₀, graded [hand], is enough (user: "a lean proof is ideal, but for continuing the work, I guess the paper proof is ok"). So other targets may build on the paper proof, always with its grade, and the formal proof stays open (reached on 24 December: `kt_cod_prv`, that RCA₀ derives the theorem as one sentence; second reader N:audit-final, a session of the same model). The paper proof is complete only when a reader independent of the proof has reconstructed every arrow on the number codes (totality of parser and comparator, legality, L1 and L2, the normal-form identities, the induction formulas, sequence comprehension) and recorded a verdict for each. On acceptance it gives two relative bounds for the covering principle (in every model of RCA₀ both are theorems in Lean: KT(Σ) implies the principle, `good_cod`, and the principle implies that no sequence of canonical codes descends, `no_descent_of_good`); exact strength, reversals, independence, and the completion of Mixed stay open.

## When to change course

Candidate A (Qi's tapes and what is built on them, `I1-PROGRAMME.md`, section 2; not stage 3) keeps its priority while it advances the programme. Progress counts only when it supplies a named programme need or materially narrows its stated settling condition. A failed prediction is informative and no reason to leave.

**The rule (user, 23 December, decision 8; it replaces the earlier rule and our proposal of the same day):** At a roadmap review, if every current Candidate A route to a named programme need is settled without supplying it, or parked with a written residual and no new proposed attack, report the impasse to the user. Compare available alternatives by the obstruction each demonstrably removes. Recommend a change of priority only on that evidence, and only to a candidate with a proved representation theorem addressing a named obstruction. A restriction on one model never counts as exhaustion of a route. The user decides.

## Open questions to the user

**Still to be asked.** On one page, in plain words, with what follows from each answer and what waits for it: `lanes/main/agents-2026-12-23/questions-page/QUESTIONS.md`. New numbers, ordered by what waits; the old number is in brackets.

| Question | Recommended |
|---|---|
| 1 (4). Shall Astra read the paper proof of FINITE PROOF? | yes; nothing sent yet |
| 2 (3). Which blocked row goes to another model first? | 12 |
| 3 (new). Is comparison under iteration met for Mixed by the theorem on critical names (N:mixed-iteration)? | no |
| 4 (9). Does the propositional calculus with Mixed tapes as ranks meet requirement 5? | no; it counts for component 10 |
| 5 (8). Does the closure of `rep S` meet decision 7? | no, not now |
| 6 (7). Does `mmp` count as a level with moving maps? | no; the condition `Own` is no longer proposed |
| 7 (1, 2). Does the side line on one measure end: no new levels, ONE MEASURE (a) closed? | yes |
| 8 (6). Does work on two measures start? | no, not now |

Dropped: 5 (a separate Lean project), because its purpose has been reached without it (`kt_cod_prv`).
