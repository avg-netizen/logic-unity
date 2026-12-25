# The open main targets, one by one

**24 December 2026, state of 16:03 CST.** A second reader compared the version of 14:17 with its sources (N:read-open-targets); what was added later names its own check, or says that it has none. Status only: what the question is, what is settled, what is left, where to read. No plans. For readers, people or models, who do not know the project.

**How to read it**
- What is called proved, settled or known here is in Lean 4 with mathlib unless something else is said. Modules are in `lean/LogicUnity/CrossRepo/`. Lean names are short; the full ones of the first version are in `agents-2026-12-23/open-targets/scratch/Names.log`, later ones in the notes named with them. `left_over`, `left_three` and `strict_pin_occurs` are only in the scratch files of their notes, not in the library.
- **Checked** means: a second reader compared the statements with the text. It does not mean that every proof was read. The second readers were sessions of one model, Claude (Opus 5.6), except where Gemini is named as reader. **N:x** is the note `lanes/main/agents-2026-12-23/x/NOTE.md`, **A-Rn** the note `tracks/A-reflection-algebra/notes/A-Rn.md`.
- **Blocked row n** is a row of [`BLOCKED-OPUS56.md`](BLOCKED-OPUS56.md): a safeguard stopped an Opus 5.6 session there. This says nothing about the mathematics; other models may take it. Unchecked reports by Gemini stand in [`PROVISIONAL-GEMINI.md`](PROVISIONAL-GEMINI.md).

**Words used throughout**
- **Tape**: a finite list of rows of numbers, each row with one more number, its stride; *valid* if it passes a simple test. **Rank**: an ordinal that a valid tape can have, by a transfinite recursion with five rules. That every valid tape has one is known only under a large cardinal hypothesis. A tape is *stable* if it passes a further test. Definitions: [`cross-root/EXPOSITION.md`](cross-root/EXPOSITION.md), section 1.
- **C** (`coreBound`): the rank of the *seed*, a tape with eight rows; a countable ordinal. **H**: a larger countable ordinal; all ordinals below it have finite names. **Mixed** tapes: a class with a program that recognizes it, all of ranks below H ([`mixed/EXPOSITION.md`](mixed/EXPOSITION.md)).
- **Total F** (`Leveled`): Laver's function F on finite tables is total. This follows from the axiom I3 (a nontrivial elementary map of some V_λ, λ a limit, into itself); it is not proved here without it. Letters with a second use: (F) is the question of section 2; F in sections 3 and 4 is a finite set; H inside a Lean name is a proof of total F.
- **Chart** of a tape: an increasing list of numbers, one for each address that the rows use, that passes a test in the finite Laver tables for every row. *Minimal*: no other chart is at most as large at every place. *Least*: at most as large as every chart, at every place.

| Target | Open question | Blocked rows |
|---|---|---|
| 1. RANK (W) | do short rows reach all large ranks? | 3, 31 |
| 2. WITNESSES (F) | does the standard completion keep a chart minimal? | 2, 8, 27 |
| 3. CLOSURE on I | S = K? | 4, 6 |
| 4. CLOSURE on E | S_E = C_E? | 5, 6, 26 |
| 5. CROSS-ROOT | does a program find the name of the rank from the tape? | 1, 7, 9, 10, 13–19, 25, 32 |
| 6. MIXED-MINIMA | does every Mixed tape have a least chart? | 11, 30 |
| 7. RECOVER | which maps show the same finite patterns? | 12, 24 |
| 8. One measure | short levels; a finite calculus that says more | 21, 22, 29 |
| 9. Track A | is every critical name a critical point? | 20, 28 |
| 10. WALLS3 | settled 25 December: every hard wall of order 3 is the value of a pattern. Order n ≥ 4 open | 37 (n ≥ 4), 38 |

## 1. RANK (W)

**Question.** Is there a number n such that for every x < U some valid tape, all of whose rows have length at most n, has a rank above x? Lean: `∃ n, RoadRankB.Reaches n`. Here U (`stableSup`) is the supremum of the ranks of the valid stable tapes that have a rank.

**Settled.** For one n the answer is yes exactly if U is at most the supremum of the ranks of such tapes (`reaches_iff_stableSup_le_allNarrowSup`, Gemini, checked N:check-rank-width).

| Width | State |
|---|---|
| n ≤ 4 | no: such tapes have rank 0 or 1 (`short_prefix_rank_le_one`, Gemini, checked N:check-gemini-1) |
| n = 5 | **open; the first open case.** Known: the supremum at width 5 is above C (`coreBound_lt_narrowSup_five`, Gemini, statement read). With at most 4 rows all ranks are known; with 5 rows and width 5 a program gives a rank for 2294 of the 2450 valid tapes, two of them only as "at least C" *(computation, N:width-five-small)*; 11 more have a rank of unknown value (`RoadRankFiveRows`, `RoadRankTopEntries`, `RoadRankThreeLeft`, our own); for the other 145 no theorem was found that gives a rank. The best lower bound for the supremum at width 5 is s·ω + ω (`five_double`, our own, N:three-left), where s is the supremum of the ranks of one sequence of tapes, the *starters* (`Stages.startTape`). It comes from one of the 11, the tape P with the rows (0,1,2)(0,1,2,3)(0,1,2,3,4)(2,3,4,5)(2,3,4,5,6), and does not decide the case. Whether P followed by (4,5,6,7)(4,5,6,7,8) has a rank is open (blocked row 31). It has one if and only if, for every m, a certain tape of 19 rows followed by 2^(m+1) moved copies of the row (14,…,21) has one (`D2_rank_iff_stripes`, Dot, checked N:integrate-dot-1). For the rows from 15 or 16 on, with all copies, the inductive certificates that such a proof uses are there for every m (`D2_stripes_red`, `D2_stripes_rich`, Dot, checked N:integrate-dot-2); for rows 9 to 13 also (`D2_first_close_red`). Row 14 and the step to the whole tape are open |
| n ≥ 6 | open for every n; only lower bounds, unless one adds a hypothesis |

**All tapes at once, lower bound (25 December 2026, N:zfc-lower), provisional [hand, one author, no second reader; uses outside Lean, part of which was only read, not built].** Z₂ with all true Σ¹₁ sentences does not prove that every valid tape has a rank: the tapes R_K with 4K+6 rows (K ≥ 2) have ranks, with supremum the ordinal of Z₂. Before, only ACA₀ and ATR₀. **Now in Lean here (N:zfc-lower-lean, N:zfc-covers-lean):** if every valid tape has a rank, no standard Bashicu matrix (any number of rows, parent form) has an infinite path of expansions (`MatrixTape.expansionsEnd_of_ranked`); the converse holds for the explicit tapes `rankWitness K` (`standard_end_iff_ranked`). Still by citation: the order type of BM4 is the ordinal of Z₂ (Goucher), Kreisel's theorem; by hand: that ACA₀ is enough for the way there. **Without hypothesis [Lean] (N:zfc-matrix-bridge):** the parent form is BM4 in the number form used here (`form_expand`, `standard_iff`); each tape `rankWitness K` (K ≥ 1) has a rank, and the supremum of these ranks is the order type of all standard matrices (`RoadMatrixTapeTypes.rankWitness_type`). In the literature (N:novelty): the first encoding and the idea of the second are hzyhhzy's; the size of the ranks and the unprovability for tapes were not found, but the weaker form for Z₂ alone follows with moderate work from two of his texts. One single tape with a rank at least that large: not decided (N:zfc-one-tape); the encoding used here cannot give one [hand], because it never adds matrix rows. The statement on long rows that was to exclude a wider method is false; a weaker one, a bound for the number of tops at one bottom, is open (N:zfc-total-f, section 4). **Qi's f (N:zfc-total-f):** Z₂ with all true Π⁰₁ sentences does not prove that f is total [Lean, checked in the sandbox on the T14 together with the outside theorems on formal proofs, which are built by us; everything on f and on matrices is in our library, `QiForm.no_certificate_pair`]. For unprovability the height of the tree of calls is enough in place of the rank (N:zfc-d-lower). Z₃ in place of Z₂: open, and harder, since it would give a single tape of height above the ordinal of Z₂ (N:zfc-d-lower, by hand, with order types from an outside Lean project that was only read).

**Below D without a large cardinal (25 December 2026, N:zfc-iblp, N:zfc-facts) [Lean, but only in a private copy: it needs the outside iBLP file, changed by us, which is not in this repository; no second reader].** D = S(2,3,4,5)(2,3,4,5,6)(4,5,6,7) and every tape reached from D by calls and cuts has a rank, with no large cardinal. So has every tape without an old row left to complete that is covered by a diagram below D; 37 of the at most 393 open five-row tapes are of this kind [ranks: Lean, same place; that they were on the list: computed]. The core (W) was compiled only in a private changed copy of the outside file. The method stops at D. It gives upper bounds only: a covered tape has rank at most the height of its diagram (`rank_le_height` [Lean here, from `Facts D`]), and D and all tapes reached from it by calls have ranks below the height of the diagram D[2] (N:zfc-d-lower). By an outside Lean project, read and not built, that height is the ordinal of Π²₁-CA₀, while the diagrams below D have the order type |Z₃|. So a rank of D does not give the well-order of these diagrams. **Now in Lean here, from hypotheses (N:zfc-iblp-lean):** from the outside facts (accessibility, copies exist, strictness of marks, and (W)), collected in `Facts D`, it follows that D and every tape reached from it have a rank (`rawD_ranked`, `below_D_ranked`). In this repository the facts stay a hypothesis, also for the 37 tapes (`RoadIblpFive.five_ranked`). In the private copy they are proved (`facts_D`), and D, all it reaches and the 37 tapes have ranks without hypothesis. Five of the six facts follow from the published outside file; (W) needs the changed copy (N:zfc-facts, section 2).

A yes at 5 is a yes for every larger n and settles (W). A no at 5 leaves every n ≥ 6 open.

**Read first.** N:check-rank-width, sections 2 and 4; `RoadRankBDecide.lean`; `ROADMAP-DETAILS.md`, "1. RANK", for the bounds at width 6.

**Unchecked or too strong.** Not checked: `GeminiRankWidthWCompression`, `…WLamReset`, `…FiveBankParity`, `GeminiRankIsolatedWidthCollapse`, `GeminiRankNoSuccCollapse`. `GeminiRankWidthFiveContinuation` and `…AllNarrowClosure` hold, but decide no width. `calibrated_not_reaches` ("no" for all n ≥ 2) has a hypothesis that is itself open.

## 2. WITNESSES (F)

**Question.** *Completing* a row of a tape inserts the entries that the row asks for, its *requests*. A fixed program, the solver, then extends each chart of the old tape to one of the new tape. If F is total and the old chart is minimal, is the new one, for every valid tape and every suitable row (one to which the completion applies) with a request? Lean: `DyadicTests.Universal H`.

**Settled.** The converse direction (R) is false under total F: a minimal chart of the completed tape can come from one that is not minimal (`reverse_false`, Codex, A-R2442 to 2444, definitions checked N:witness-read). For *least* charts this cannot happen, also under total F (`target_least_projects_least`, Dot, proved again in N:witness-read). No counterexample to (F) is known.

**Left.** Two families of tapes were studied. In the first (F) holds (A-R2440, 2441, Codex; taken from the notes). The second, the *raised family*, has parameters q, d (powers of two) and n, with 2d ≤ n and n + 1 < q; all rows on it assume total F. A *triple* is one word of the tables that makes two prescribed moves in a row. "Comparison": certain numbers have a *height* and are good or bad; for every bad one there is a good one that is higher, up to a fixed bound, or smaller at the same height.

| Case | State |
|---|---|
| tapes outside the two families | everything open. For every tape (F) is the same as a question on finite tables: is the reply of the smallest number that solves the row minimal among the replies of all numbers that solve it (`universal_iff_numeric`, Dot, checked N:integrate-dot-2)? This restates (F) and settles no case |
| raised, n < 4d | (F) holds (`Range.four`, Codex) |
| raised, 4d ≤ n < 8d, a certain triple does not exist | (F) holds (`Range.no_fork`, Codex) |
| raised, d = 4, n ≤ 32 or q + n < 2^2059; so all n if q < 2^2058 | (F) holds: the triple does not exist (`four_every_through_thirtytwo`, `four_every_lt_tower2059`, Gemini, checked N:integrate-gemini-9; for n = 16 also `every_four_sixteen`, Dot, by another proof, checked N:integrate-dot-1). Dot's proof needs a second source for the triple before; for d = 8 there is none (`second_source_iff`) |
| raised, d = 8, n ≤ 64 | (F) holds (`eight_every_through_sixtyfour`, Dot, checked N:integrate-dot-2). The proof does not decide whether the triple exists. It works for d = 4m, n ≤ 8d, m ≥ 2 a power of two, if at q = 0 the triple exists for (m, 4m). For m = 2 it does; for m = 4 it does not, so d = 16 is not reached; for m = 8 (d = 32) this is open |
| raised, d ≥ 16, n = 4d, the triple exists | open; the **first open cases of this family** are d = 8, n = 65; d = 16, n = 64; and d = 4, n = 33 only with q + n ≥ 2^2059. The comparison at one height (`window_four_iff`, Gemini, statement read; `window_four_iff_slice`, Gemini, checked N:integrate-gemini-3). Whether the triple exists: for d = 2 yes (`fork_d2`, same), but there no tape of the family has a request, so nothing is to be shown; for d = 4 no, if n ≤ 32 or q + n < 2^2059; for d ≥ 8 open. If it exists for d and 4d, then for 2d there is none with n < 16d (`no_fork_below_eight_of_lower_fork`, Gemini, checked N:integrate-gemini-7) |
| raised, d ≥ 16, 4d < n < 8d, the triple exists | the comparison at the heights from the first triple on (`window_at_firstFork_iff`, Gemini, statement read) |
| raised, n ≥ 8d (for d = 8: n > 64) | the comparison at all heights in the upper half (`all_layouts`, Codex, for d ≥ 3; statement read) |

One failure in this family would refute (F) (`failure_from`). A proof for it would settle this family only.

**Read first.** N:check-witness-forward, sections 2 and 4; [`full-i1-2026-12-20/WITNESSES.md`](full-i1-2026-12-20/WITNESSES.md).

**Unchecked or too strong.** Only some statements were read of `GeminiWitnessForward{Contest,Raised,Spine,Band}`. `…Window` and `…FirstFork` hold and settle no new case. `…SplitBound` is unfinished; the three results of its header are now proved in `GeminiWitnessForwardSplitBoundComplete` (Gemini, checked N:integrate-gemini-3), and they settle no new case.

## 3. CLOSURE on I

**Question.** Let Ω be a well-order in which every countable set is bounded, and I the system of facts on finite increasing lists of points of Ω that is described in the residual note below. A *copy* of a finite set F is an increasing map on F that keeps all facts and all their negations. S is the least point such that every F has a copy below S. K is the least point d such that every F has a copy below d that fixes the points of F below d. Is S = K, for every such Ω? Lean: `stageOneI reg = leastCoreI reg`.

**Settled.** S ≤ K. S < K holds if and only if one of two cases occurs, which exclude each other (`signed_gap_exact`, our own; `left_over`, N:check-closure-i): *cuts*, points that certain facts do not cross, are cofinal below S, or there is a last cut below S, each time with a further condition.

**Left.** S is a *positive core* if every F has an increasing map into the points below S that keeps the facts, not always their negations, and fixes the points of F below S. The *next positive stage* of z is the least d ≥ z such that every F has such a map into the points below d that fixes the points of F below z.

| Part | Narrowed by |
|---|---|
| 1. cuts are cofinal below S. A failure then needs an infinite pattern of replies, S a positive core, and S reached from some point below it in finitely many positive stages | Gemini (`stageOneI_posStage_classification`, checked N:check-closure-i). Equivalent to a failure: one row that is false with last point S, but true with last point y for y arbitrarily late below S (`gap_iff_broken`, our own, checked N:read-cofinal) |
| 2. a last cut, and S is no positive core. Then S = K is false | Dot, checked N:integrate-dot-1 and N:integrate-gemini-9. There are a last cut a and a point b, a ≤ b < S, such that every F has a map into the points below S that keeps the facts and fixes the points below b, but not every F has one that also fixes b. Either b is a positive core, or between a and b there is a positive core p with rows [p, y, z] in which the distance from y to z passes every finite number (`classIII_core_failure_or_unbounded_between`). In the second case either one y does for all numbers, or a row headed by such a p passes a point that is no positive core and that no earlier such point reaches (`first_positive_failure_wide_loss_or_unbounded_crossing`). Neither is excluded. If b is a positive core above a and [a, b, c] is a true row for some c (a *pin* from a to b), one of three things holds (`core_predecessor_wide_barrier`): pins to b come from arbitrarily late points below b; or for a positive core p with a < p < b one y does for all numbers, as in the second case; or there is one finite set H such that every map of H into the points below S that keeps the facts and fixes the points below b moves b downwards or to a point to which b has no pin. If b moves up to such a point t, some true row ends in t that has another point from b on, or that is false with last point b and has a gap longer than ω (`nonpin_core_long_gap`). Not treated: b = a, and b without a pin from a |
| 3. a last cut, and S is a positive core | in the subcase that the next positive stage of every z < S is below S, the first failure is through a negated fact only (Gemini, checked). Exact form, in that subcase: S = K if and only if, for every finite F from the last cut on, the points of F from S on can be moved arbitrarily late below S by a copy that also keeps, with the points below S held fixed, every fact and every negation of a fact over F whose first point is a positive core below S (`eq_iff_core_heads_kept`, our own, checked N:read-closure-i). Outside it the copy must also keep those with a single point at S or later whose first point z < S is no positive core and has S as next positive stage of its next positive stage (`posCore_lastCut_eq_iff_kept`, Gemini, checked N:integrate-gemini-3). In both subcases a failure gives one fixed fact, with first point between the last cut and S, whose truth value changes under such copies arbitrarily late below S (`posCore_lastCut_changed_row`, same) |

S = K needs a failure excluded in all three; part 2 must not occur at all. No failure is known to occur. None of the three comes first.

**Read first.** N:check-closure-i, sections 1 and 3; [`full-i1-2026-12-20/I-SIGNED-RESIDUAL.md`](full-i1-2026-12-20/I-SIGNED-RESIDUAL.md).

**Unchecked or too strong.** "Unconditional" in the reports on `GeminiClosureI{PosStages,PosCoreLastCut,ReplyMatrixBounds,Obstructions}` means "without large cardinals", not "without hypotheses". `GeminiClosureI`, `…Round2`, `…MatrixBranches` were not part of the check.

## 4. CLOSURE on E

**Question.** The same kind of Ω, and a second system E, whose *rows* compare two increasing lists. S_E is the first stage: the least strict upper bound of the least tops of all finite demands, without parameters, that can be met. C_E is the limit of the stages that allow parameters below the stage before. Is S_E = C_E? Equivalent: every finite set F has an increasing map on F that is the identity below S_E, has values below S_E, and sends rows to rows. Lean: `(iterCore hreg 1).1 = coreLimit hreg`.

**Settled.** S_E ≤ C_E, and several exact forms of the question (`stageOne_eq_coreLimit_iff_straddle` and others, our own). No theorem is known that carries an answer from I to E or back; the proof of the settled question on I (copies that keep facts only, A-R2312) does not work on E, where no point separates the rows as a cut does on I (N:closure-e-transfer, no second reader yet).

**Left.** If S_E < C_E, there is a certain point u, everything from an earlier point up to it is dealt with, and one of these holds (`left_three` in N:check-closure-e; from modules by Gemini, Antigravity and mainly Dot, main statements checked there). A *pin* is a certain row that sends one point, its source, to a larger one, its target, below a still larger roof. m is the greatest point that u reaches.

| Case | State |
|---|---|
| 1. a long pin from u on: its roof is below m, and there is a point between its target and its roof | open |
| 2. a movement from x to a larger y, with u fixed, both below m, and a roof above m | open |
| 3. sources of pins, all reaching m, accumulate at a point between u and m | open |

These are necessary conditions for S_E < C_E, not sufficient ones. To prove S_E = C_E it is enough to exclude all three in the setting of `left_three`; case 1 taken alone does occur, under a normal measure (`strict_pin_occurs`, N:check-closure-e).

**Another way.** A sufficient condition for S_E = C_E: *walls*, points p such that no row with a roof above p moves an entry at or below p (and one more condition), come arbitrarily close to S_E (`stageOne_eq_coreLimit_of_cofinal_walls`, our own, checked N:read-two-pins); whether they do is open. The point after a wall is a wall; what is open is the step at a limit of walls (`wall_succ`, `gap_stuck`, our own, checked N:read-walls). For the first one that the older laws do not pass, l = (ε₀·ω+3)·ω, it is known: l is no wall, the next wall is l+ε₀·ω+3, and after it the walls repeat as from 0 (`not_wall_l`, `next_wall_eq_l_add_D`, `wall_l_add_D_add`, Gemini, checked N:integrate-gemini-1). The same step, by ε₀·ω+3, leads on after every (ε₀·ω²)·n with n ≥ 1 (`wall_l1_mul_succ_add_D`). It breaks down at their limit l′ = ε₀·ω³: no point from l′ to l′+ε₀·ω+3 is a wall (`not_wall_lOm_le_add_D`; both Gemini, checked N:integrate-gemini-2). The next wall after l′ is l′+ε₀·ω+4. In general the first wall after ε₀·ω^(k+2), for a finite k, is W = ε₀·ω^(k+2)+ε₀·ω+3+k, and after W the walls repeat as from 0; so the step grows by one with each exponent, and walls come arbitrarily close to ε₀·ω^ω (`not_wall_LT_lt_WT`, `wall_WT`, `wall_DT_mul_add_iff`, `closedUnderD_LOmTower`). From ε₀·ω^ω to below ε₀·ω^ω+ε₀·ω+ω there is no wall (`not_wall_LOmTower_lt_add_omega`; all Gemini, checked N:integrate-gemini-4). The next one is ε₀·ω^ω+ε₀·ω+ω+1; after ε₀·ω^(ω+k) it is ε₀·ω^(ω+k)+ε₀·ω+ω+1+k; after ε₀·ω^(ω·2) it is ε₀·ω^(ω·2)+ε₀·ω+ω·2+1, and after each of them the walls repeat as from 0 (`wall_WOmK`, `not_wall_LOmK_lt_WOmK`, `wall_WOm2`, `wall_DOm2_mul_add_iff`, Gemini, checked N:integrate-gemini-7). The same holds for all finite m ≥ 1 and k: after ε₀·ω^(ω·m+k) the next wall is ε₀·ω^(ω·m+k)+ε₀·ω+ω·m+1+k; after ε₀·ω^(ω²) it is ε₀·ω^(ω²)+ε₀·ω+ω²+2, and the walls repeat (`wall_WOmMK`, `not_guard_LOmMK_lt_WOmMK`, `wall_WOmSq`, `not_guard_LOmSq_lt_WOmSq`, `wall_DOmSq_mul_add_iff`, author unknown, checked N:check-e-wall-limit). So walls come arbitrarily close to ε₀·ω^(ω²+1). Further limits are open; that walls come close to S_E is not known. In general one point is enough at each limit: S_E = C_E follows if, for every limit l < S_E of walls that is no wall, the last point m₀ before the first one that l does not reach is a wall whenever m₀ < S_E; m₀ is the first guarded point from l on (`stageOne_eq_coreLimit_of_limit_first_guard_wall`, `guard_of_first_unreached`, same source, same check). Whether m₀ is always a wall is open.

**Read first.** N:check-closure-e, sections 1 and 4; [`claude-2026-12-22/E-RESIDUAL.md`](claude-2026-12-22/E-RESIDUAL.md).

**Unchecked or too strong.** "Unconditional" in the report on `GeminiEClosureHorizon` is wrong as a word: its two main theorems assume S_E < C_E. Of Dot's 48 modules the 26 `Terminal*` are read in their main statements only.

## 5. CROSS-ROOT

**Question.** Is there one program that takes a tape alone, halts whenever the tape is valid with a rank below H, and then returns a finite name of this rank? Lean: `MainQuestion` in `RoadCrossRootMainOpen`; "program" is a partial recursive function. Two weaker questions ask it only for the tapes of a class `OrdC` (`NamesC`) and of a larger class `OrdA` (`NamesA`), both defined by closure under fixed operations on tapes: `MainQuestion` implies `NamesA`, and this implies `NamesC`. `MainQuestion` is equivalent to one step: for a valid tape whose rank is below H and is the supremum of the ranks of a computable sequence of tapes, a program finds a name of it from the tape and a name of the rank of the first member (`mainQuestion_iff_limitStep`, our own, no second reader yet). Such a program must use the shape of the tape: there is a computable system of other objects, ranked by the same rules with ranks ≤ ω·2, for which no program finds the names (`no_program`, same).

**Settled.** Each of the three holds if and only if some program compares the ranks of any two valid tapes in question (`mainQuestion_iff_comparesOn`, `namesC_iff_comparesOn`, `namesA_iff_comparesOn`, Gemini, checked N:check-gemini-1). The comparison that we have is never wrong, and it is known on which pairs it halts (`compare_ranks`, checked N:audit-18); not on all pairs of `OrdC`.

| Class of tapes | A program for names |
|---|---|
| `NamedC tabS`, which contains the class `OrdK` | yes (`names_named`, `names_ordK`, checked N:read-names). The program never gives a wrong name, on any tape (`names_right`) |
| `NamedC tabW`: more products and powers | yes (`names_tabW`, checked N:eps-table-read) |
| `NamedC tabPhiOm`, which contains it: products and powers may also use blocks whose rank is any epsilon number below φ(ω,0) | yes (`names_tabPhiOm`, Gemini, checked N:integrate-gemini-1) |
| `NamedC tabTrans`: the same with any epsilon number below φ(ω,φ(ω,0)); φ(ω,x) lists the common fixed points of all φ(n,·), n finite | yes (`names_tabTrans`, Gemini, checked N:integrate-gemini-4) |
| `NamedC tabOmPlusOne`: the same with any epsilon number below φ(ω+1,0), the first fixed point of x ↦ φ(ω,x) | yes (`names_tabOmPlusOne`, Gemini, checked N:integrate-gemini-7) |
| `OrdC` | **open** (`NamesC`). It would follow from one computable list of *blocks* (parts of tapes) for the ordinals e = ω^e from φ(ω+1,0) on and below C, with a side condition (`namesC_of_phiOmPlusOne_gap`, Gemini, checked N:integrate-gemini-7); the converse is not proved. φ(ω,0) is the supremum of ε₀, ζ₀, φ(3,0), …, the first fixed points of x ↦ ω^x, x ↦ ε_x, x ↦ ζ_x, … |
| `OrdA` | **open** (`NamesA`), but the same question as for `OrdC`: `NamesA` holds if and only if `NamesC` does (`namesA_iff_namesC`, our own, one step by Gemini, no second reader yet). |
| `OrdB`: `OrdA`, where some parts that become blocks only after a call are added as blocks | **open**, and again the same question as for `OrdC` (`namesB_iff_namesC`); so for every class made from `OrdB` by an operation for which a program computes a name of the result from names of the parts (`names_with_iff`). On a part of `OrdB` a program for names is known (`namesF_right`) |
| `OrdE`, which contains `OrdB` (`ordB_sub`): closing rows after any word of steps after any block are added | **open**. The answer is yes exactly if it is yes for `OrdC` and a program computes certain steps to larger epsilon numbers on names, the next epsilon number among them (`ordE_iff`); a program for c ↦ ε_c on names would be enough for these steps (`jump_of_eps`). One table settles all classes up to `OrdE`, if its blocks from φ(ω,φ(ω,0)) on and below C also carry a copy of themselves (`ordE_of_startTab`); once `OrdC` has names, it is enough that such blocks exist there (`ordE_of_gap`), which is open. For the class `OrdJ` between `OrdB` and `OrdE` only the next epsilon number is needed (`ordJ_iff`); it is known if the last epsilon number up to the given ordinal is below φ(ω,0) or at least C (`next_known`). So `farQ` and all calls of `farP` have names by one program (`far_named`, `namesH_right`). For `OrdB` and `OrdE` a test for membership ends on every valid tape with a rank (`ordB_test`, `ordE_test`). These two rows: our own, no second reader yet. Calls lead out of `OrdE`: one goes from a tape of it with 24 rows to one outside, with a rank below H (`call_leads_out`, Gemini, checked N:integrate-gemini-7) |
| `OrdG`, which contains `OrdE` (`toG`): certain rows that keep the rank or only raise a factor ω are added | **open**, and the same question as for `OrdE` (`ordG_iff`, our own, N:idle-rows, no second reader yet) |
| all valid tapes with a rank below H | **open** (`MainQuestion`). Some lie outside `OrdA`: four with 4 rows, all of rank 0; one with 7 rows, which is in `OrdB` and has a known name (`seven_name`, our own, checked N:read-seven-rows); others, which are in `OrdE` (`known_in`). Outside `OrdE` are the four with 4 rows (`four_outE`) and, by the test, 42 of 336 tapes with 7 rows *(computation)*, one of them checked in Lean (`outT_spec`); 23 of these 42 are in a larger class `OrdG`, for which one program finds a tape of `OrdE` with the same rank (`finds_ordG`, our own, N:idle-rows, no second reader yet); the other 19 have no answer, 18 of them with a row (3,4,5,6,7)/2 |

Every ordinal below H is the rank of some tape in `OrdK` (`ordK_ranks`, checked N:read-names); open is how to read the other tapes. Also open, without effect on these three: a lower bound for the number of rows (`ThirdJoint`, `ThirdAll`; N:check-lower-bounds). The same module states others, as whether every valid tape has a rank (`AllRanked`).

**Read first.** [`cross-root/START-HERE.md`](cross-root/START-HERE.md), then `cross-root/EXPOSITION.md`, sections 4 and 7. `cross-root/STATE.md` is the full list, for people who work on it.

**Unchecked or too strong.** `CompareC`, `CompareA` are refuted for the two given programs only (Gemini, checked N:check-compare-gap); theorems with them as hypotheses say nothing. Not read, and no open item depends on them: `GeminiCrossRootUninscribedSteps`, `GeminiCrossRootTwoCuts` (N:check-uninscribed), `GeminiCrossRootMstar` (N:check-lower-bounds).

## 6. MIXED-MINIMA

**Question.** If F is total, does every Mixed tape have a least chart? Lean, for Mixed tapes over the standard base ε: `MixedLeast`.

**Settled.** Not every valid tape has one, under total F: a tape with four rows has none, and it is not Mixed (`Counter.no_least`, `counter_not_mixed`). Every Mixed tape begins with the same three rows, the *stem*. The stem alone has the least chart 0, 1, 2, 4, 256, without any hypothesis (`stem_least`, our own, checked N:audit-10).

**Left.** For no Mixed tape is it known whether it has a least chart. The shortest is the seed, with eight rows; every other has at least 22 (`shortest_iff`, `next_rows`). For the seed, under total F (`RoadMixedLeastSix`, our own, checked N:read-4):

| Place in the chart | State |
|---|---|
| 1 to 5 | a least chart, if there is one, begins 0, 1, 2, 4, 256 |
| 6 | then comes v, the least t such that one word of the tables first moves 4, sends 4 to 256 and 256 to t (`gain_six`). v ≥ 2^(2^2059). The exact value is open; no source found asks for it (N:open-value; some older papers were not opened). Named upper bound: v ≤ N with γ_N = j₍₁₃₎(γ₁₆), now in Lean under total F (`greedy_six_bounds`, Gemini, checked N:integrate-gemini-9) [source: github.com/hzyhhzy/laver-table-results, commit e293216, under I3; the critical sequence rechecked by hand]. Dougherty's possible value 2^(2^2059) was for j₍₁₁₎(γ₄) and is refuted (Qi, arXiv 2501.06733v5, Prop. 1.3) |
| 7 | then comes w, the least s such that one word first moves 4 and sends 4 to 256, 256 to v and v to s (`gain_seven_least`, our own, not checked). Open: whether a number larger than v at place 6 allows one smaller than w here; then there is no least chart (`no_least_of_smaller`). It would be enough that the number to which j₍₁₃₎ sends 256 is smaller than w (`no_least_of_j13_beats_w`, Gemini, checked N:integrate-gemini-9); not known |
| 8 to 10 | one word each (`eight_iff`, `nine_iff`, `ten_iff`, `RoadMixedSeedCriterion`, our own, not checked). The least values one after another give a chart G. The seed has a least chart exactly if at none of the places 6 to 10 a larger number earlier allows one smaller than in G (`seed_criterion`); all five are open |

**One way narrowed.** A least chart is also excluded by a number y ≥ 512, not too large, from which a chain of single steps leads back to 4 (`no_least_of_returns`). Between 256 and 2^(2^2059) there is no y with such a chain back to 4, nor back to any r with 2 ≤ r < 256 (`returns_below_256_far`, Gemini, checked N:integrate-gemini-9, no hypotheses). Larger y: open.

**Read first.** N:least-six; N:read-4, section 2; `mixed/EXPOSITION.md`, section 4.

**Unchecked or too strong.** The older phrase "`floorChart` is the least chart if it is admitted" says nothing: this list is a lower bound for all charts of the seed, but no chart (`floor_not_admitted`). The lower bound for every Mixed tape in `GeminiMixedMinimaResidual2` is not checked.

## 7. RECOVER

**Question.** A *mover* is an elementary map of V_λ, λ a limit, into itself that moves something; words in one letter turn it into further maps. A finite pattern says, for finitely many points below λ and finitely many words, which point is less than which, and which word sends which point to which. Which movers show the same finite patterns? The answer that is sought has no Lean name; the notion is `RoadRecover.Observes`.

**Settled** (our own; if there is no mover, the statements on movers are empty).

| Points | State |
|---|---|
| *critical points* of the words, the first points that they move | all movers, on all λ, show the same patterns (`named_invariant`) |
| one arbitrary point, which may be another one for each mover | the same (`one_invariant`, checked N:read-4) |
| any finite number, for the movers a·v and v on one λ, where a·v is a applied to v | these two show the same (`app_observes_iff`) |
| two points, for movers not related in this way | the same patterns if no word of the pattern sends one point to the other (`two_invariant_of_no_edge`), and for every pattern with one word only (`two_invariant_singleton`). In general **open**; it is equivalent to equality of certain finite tables for every n (`two_recover_iff_eqBandAtlas`), these are equal for n ≤ 6, and n ≥ 7 is left (`two_recover_iff_from_seven`; all by Gemini, checked N:integrate-gemini-3, N:integrate-gemini-8). Also settled, for all words w and u: patterns whose words are composed from w, w·w, w·(w·w), … (`two_invariant_towerMonoid`), and the pairs w and w∘u, w and u∘w, w·u and w∘u, w and w·(w∘u), w and w·(u∘w). For two words with different critical points all patterns are the same for both movers if and only if both movers, or neither, have a point from the larger critical point on where the two words agree (`two_invariant_pair_iff_coinc`; Gemini, checked N:integrate-gemini-8) |
| three or more points, for movers not related in this way | the same patterns if no word of the pattern sends one point to another (`fin_invariant_of_no_edge`), and for every pattern with one word (`fin_invariant_singleton`; both Gemini, checked N:integrate-gemini-7). Also for every set of words that are powers of one word under composition (`fin_invariant_comp_powers_cor`), or composed from w and w·w (`multi_invariant_selfAppSemigroup`), and for words that keep to separate bands (`fin_invariant_band_separated_powers`). Writing the same word u in front, w ↦ u·w, does not change the question (`recover_image_app_iff`; all Gemini, checked N:integrate-gemini-8). In general **open**; it is equivalent to equal tables `Atlas` for every n, equal for n ≤ 6, open from n = 7 on (`recover_iff_from_seven`) |
| the tables `Atlas` for n ≥ 7, by position of the point | equal for every n below μ and from γ(n−2) on (`lowerBandAtlas_eq`, `upperBandAtlas_eq_unconditional`). Left: for n = 7 the points in [γ(3), μ₄); for n = 8 those in [σ, γ(4)); for n = 9 those in [μ, γ(4)); for n ≥ 10 those in [μ, γ(n−2)). Here μ is the least upper bound of the z(y) with y < γ(1), σ that of the z(y) with y < μ, μ₄ is μ formed for the fourth left power of z; γ(1) < μ < γ(2) < σ < γ(3) < μ₄ < γ(4) (Gemini, checked N:integrate-gemini-8) |

For actions in general, not only movers, the patterns can differ already at one point, under total F (`separation`).

**Read first.** `ROADMAP-DETAILS.md`, "RECOVER"; N:recover-one; N:read-4, section 1.

**Too strong.** The header of `GeminiRecoverUnrelatedMovers` says that it resolves blocked row 12, the whole question. Proved there and in `…2` are the equal tables for n ≤ 5.

## 8. One measure

**Question.** L_δ[V] is the constructible hierarchy up to δ, built with a predicate for a family V of subsets of κ; V is a normal measure on κ as far as this level sees. (a) Can any two such levels be compared, by iterated ultrapowers? (b) Is there a finite calculus of patterns, with programs for occurrence and least copies, that goes beyond order and sums of the points κ_x of an iterate? Neither question has one Lean name.

**Settled.** (a) For all limits δ, δ′: the iterates of length θ (regular, uncountable, above both), if well-founded, are comparable (`limit_compare_theta`, checked N:audit-late). Two given measures on κ ≤ κ′ are compared if δ and δ′ are limits at least κ⁺ of L[V] and κ′⁺ of L[V′] (`two_kappas`, checked N:close-readings). (b) For order with sums, closed finite sets have a calculus with a representation theorem; for order with moving maps there are several ([`stage-3/EXPOSITION.md`](stage-3/EXPOSITION.md), sections 2 and 3).

| What is left | State |
|---|---|
| (a) a short level (δ below κ⁺ of L[V]) against a long one, V′ on κ′ > δ, κ′ regular and uncountable; the iterate of length κ′ well-founded | the iterate is a level of V′ if V is a normal measure up to κ⁺ of L[V] (`short_normal`), or if some κ₀ < κ′ has a measure V₀ that is normal up to κ₀⁺ of L[V₀] (`short_below`; both our own, no second reader yet). What is left is one definition, `ShortRest` (N:short-below, section 4). For κ = κ′ it can fail (`short_same_kappa`) |
| (a) the rest: two short levels; where well-foundedness is only a hypothesis; Łoś's theorem at some cardinals δ | listed in `ROADMAP.md`, "Open in ONE MEASURE (a)". Nothing in the programme is known to need them; closing (a) is proposed, the user decides |
| (b) all patterns with sums and moving maps together | **no**: no program decides which occur along ω, or along any other infinite ordinal. The reduction is in Lean (`compile_iff_nat`, `compile_iff_ord`, Gemini, checked N:check-meas-omega); the last steps are by hand and quote the theorem of Matiyasevich, Robinson, Davis and Putnam |
| (b) such patterns with three moving maps | **no**, as for all patterns: the reduction is in Lean (`compile3_iff_nat`, `compile3_iff_ord`, Gemini, checked N:integrate-gemini-2), the last steps by hand, the same theorem quoted |
| (b) such patterns with one moving map | along ω a program decides which occur, and lists the minimal copies: by hand, Presburger's theorem quoted (N:measure-small-class, our own, second reading by Gemini, compared in N:integrate-gemini-2); the bound for the seeds of small copies is in Lean (`oneMover_shrink_bounded_seeds`, Gemini, checked N:integrate-gemini-5). Longer orders: which patterns occur can change at each ω·k and no more from ω² on (`sepPat_not_occurs_mul`, `one_mover_long_orders_equiv`, Gemini, checked N:integrate-gemini-2); that it is decidable there, too, is by hand by Gemini, no second reader |
| (b) such patterns with two moving maps; a level for a smaller class | open |
| (b) a calculus with functions of L_δ[V], so that it says something about V | for any finite list of functions κⁿ → κ in L_δ[V], and patterns in which every point is named by a term in these functions: occurrence, least copies along well-orders, their comparison, and recovery hold in one theorem each (`GeminiMeasTermCalculus`, Gemini, checked N:integrate-gemini-9). They depend on V only through the comparison of the terms almost everywhere, and a list with the characteristic function of a set X sees whether X is in V (`charFn_sees_measure`). Without the condition on names, least copies can fail (`ki_unary_swap_no_least_copy`). **Open:** programs, and patterns with points not named by terms |

**Read first.** `stage-3/EXPOSITION.md`, sections 4 and 5; N:check-meas-omega; for (a) N:close-a, section 6, with N:close-readings.

**Unchecked or too strong.** "No program lists the minimal copies" is too short: shown is that none gives the *complete* list for every pattern. `GeminiMeasBothNewMovers`, `GeminiMeasBothClosedPrimrec`: statements read, proofs not.

## 9. Track A

**Question.** Four families of names over ℕ, from pins, Laver tables, idempotents and critical points, satisfy the same laws under total F. Are they one family? Equivalent: is every critical name a critical point? In plain terms: u₀, u₁, … is a certain sequence of words. If uᵢ and uᵢ₊₁ send the critical point number n to the same place, is n a value of uᵢ? Lean: `Limit.Exact (root H)`; the equivalence is `four_same_iff`.

**Settled.** Each family maps into the critical names in exactly one way (`four_unique`), and the first three are equal (`three_same`; our own).

| Pairs (i, n), under total F | State |
|---|---|
| n ≤ 6, n = 8, and n = 7 with i ≠ 0 | yes (`counterexample_lower_bound`, Gemini, checked N:check-limit-exact) |
| (0, 7) | open, the first pair not settled. If u₀(7) = u₁(7), the answer to the whole question is no; if they differ, only this pair and (0, 11) are settled, for the two have the same answer (`exactAt_root_0_11_iff_0_7`, Gemini, checked N:integrate-gemini-1). The two words that would have given a yes are excluded (`W66_not_mem_inv_0`, `W108_not_mem_inv_0`, Gemini, checked N:integrate-gemini-7) |
| (0, 9), (0, 10), (0, 12), (2, 12), (2, 16), and (2, n*) for one n* with 16 < n* < κ₄ | yes (`GeminiTrackAExactTransfer`, Gemini, checked N:integrate-gemini-1) |
| i = 0, 1, 2 and 9 ≤ n < κ₄, where κ₄ is the first number that u₄ moves; κ₄ ≥ 256 | all others open. The transfer by words uᵢ·c gives no n from 13 on for i = 0 and none from 8 on for i = 1 (`no_rangeU_0_transfer_above_12`, `no_rangeU_1_transfer_above_7`, Gemini, checked N:integrate-gemini-1); for i = 2 it gives no n above 12 except 16 and n* (`no_rangeU_2_transfer_other_above_12`, Gemini, checked N:integrate-gemini-2). Other ways are not excluded |
| n ≥ κ₄ | settled for the n that come from 0 and 3 by the maps uⱼ. It suffices to treat the n that are not uⱼ(m) with m < n (`exact_iff_primitive_care`, Gemini, checked); for them only the last i is settled |

**Read first.** [`track-a/EXPOSITION.md`](track-a/EXPOSITION.md), section 4; N:check-limit-exact, section 3 (its summary of what is left has no second reader).

**Too strong.** In the memos on `GeminiTrackALimitExact` and `…2`: "unique smallest open pair", "finite-table barrier", and that a search in tables is "mathematically doomed". A yes would not give one *construction* that produces all four families.

## 10. WALLS3

**Question.** Pure R₃ is the class of ordinals with three relations ≤₁, ≤₂, ≤₃ (Carlson's relations of elementarity, without addition). A finite pattern with these relations has a *value*, the least possible largest point of an increasing map into the ordinals that keeps the relations (others may appear). The *core* is here the supremum of the values. A *hard wall* is a point H such that no point at or below H is ≤₁ a point above H. Every value is a hard wall. Is every hard wall below the core a value? Lean: `HardWallConverseN 3`. For orders 1 and 2 the answer is yes (`hardWallConverseN_one`, `hardWallConverseN_two`). Reopened by the user on 25 December.

**Answer: yes** (`RoadWalls3CoverExact.walls3`, without hypotheses, N:walls3-cover-row). The reason is a statement on finite sets of ordinals: a covering of such a set that cannot be made smaller at any point adds no relation (`minimal_exact`). It uses no description of R₃ and no numbering of the walls. The table shows what was known before; its laws stay correct and describe the walls explicitly. Open is the same question for orders n ≥ 4 (`HardWallConverseN n`): for every n ≥ 3 the rows one to three are exact (`minimal_exact_three`), and the first new relation of any row k needs a crossing: a < b < y with a ≤ₖ₋₁ b, b ≤ₛ y but not ≤ₛ₊₁, a ≤ₛ₊₂ y, 1 ≤ s ≤ k − 2 (`RoadRowCrossing.crossing_row`) [Lean]; missing is that such a crossing does not occur for k ≥ 4 (N:walls3-cover-row, section 4).

**What follows for order 3** [Lean, N:walls3-consequences]. The hard walls are exactly the values, also without the bound by the core (`hardWall_iff_three`); the core bound is the least ordinal that is ≤₁ every ordinal above it (`core_isLeast_three`); every finite set of ordinals has an isomorphic copy inside the core (`exists_copy_three`). Every abstract pattern of order 3 occurs as a finite set of ordinals in pure R₃, below any covering of it (`RoadWalls3Patterns.exists_exact_below`, `pattern_occurs`, N:walls3-text). Minimal coverings are unique: every pattern of order 3 has a pointwise least covering, and it adds no relation (`unique_three`, `isoCopy_three`, `pattern_least` [Lean, N:isominimal-three]); it is also the least covering for the rows one to three of every pure Rₙ, n ≥ 3 (`pattern_least_rows` [Lean, N:isominimal-three-add]). The core is not an initial segment of the ordinals, for any order n ≥ 3 (`RoadWalls3CoreGap.core_not_initial` [Lean, N:isominimal-three]; [source for order 3: Carlson 2009, section 16; Wilken 2020, end of 21.4]). Open for order 3: which ordinals below the core bound are missing in the core, and a program that compares values.

**With addition** [Lean, N:walls3-additive]. In R₃ with addition a minimal covering of a finite set closed under summands adds no relation either (`RoadWallsAddThree.minimal_exact_add`), so below every covering there is an isomorphic copy inside the core (`RoadWallsAddCore.exists_copy`). For the walls the answer is different: the values are the hard walls that lie in the core (`value_iff`), and all hard walls below the supremum of the core are values exactly if the core has no gap (`walls_are_values_iff`): with a hard wall κ also κ + x is one for x < κ, and it is no value if x is a gap (`gap_wall`). The core has a gap for every order n ≥ 3 with addition (`RoadWallsAddGap.core_not_initial`), so there some hard wall below a point of the core is no value (`wall_not_value` [Lean, N:isominimal-three]). So the answer of this section holds for the pure relations only. Minimal copies are unique in R₂ and R₃ with addition too: every finite set closed under summands has an isomorphic copy inside the core that lies below all its coverings (`RoadWallsAddUnique.unique_add`, `isoCopy_add` [Lean, N:isominimal-three-add]). Every abstract pattern of order 2 or 3 with addition occurs as a finite set of ordinals closed under summands, inside the core and below all its coverings; the laws of such a pattern are necessary and sufficient (`RoadWallsAddPat.occurs`, `occurs_iff` [Lean, N:patterns-add-occur]). Carlson had stated that gaps are to be expected for the elementary definition [source: Carlson 2009, section 16].

**Notation.** T is the target of the first proper ≤₃-pair, C the order type of the values of order 2, E the least epsilon number above C, L = T·E. The hard walls below the core are numbered in increasing order; H₀ is the wall with number E.

| Part | State |
|---|---|
| below L·ω | settled: all hard walls are values, and any two points are compared by a finite reduction to order 2 and the first ≤₃-pair (`local_hardWallConverse_root_omega`, `R3_compare_through_epsilon_root_omega`, Dot, checked N:integrate-dot-2-walls) |
| walls whose number is no epsilon number | cannot be the least counterexample, for any order from 2 on (`least_missing_wall_index_epsilon`, Dot, checked N:integrate-dot-2-walls) |
| H₀, the first wall from L on | settled: H₀ = L·ω + L, the value of the pattern x < a < t < y with x ≤₂ y and a ≤₃ t (`first_roof_value`, our own, N:first-roof) |
| walls whose number is an epsilon number, but no limit of epsilon numbers | cannot be the least counterexample, for any order from 2 on (`least_missing_index_limit_of_epsilons`, our own, N:first-roof) |
| walls whose number is not in the range of φ_(ω·2), the Veblen function of index ω·2 | cannot be the least counterexample, for any order from 2 on; the walls are given by explicit laws (`least_missing_index_phiOmegaDouble_range`, Dot, checked N:integrate-dot-walls3) |
| walls whose number is above E and in the range of φ_(ω·2) | settled with all others by `walls3` (`converse_three_iff_phi` had reduced the question to them, N:integrate-dot-walls3); an explicit law holds for them too, except at the strongly critical numbers φ_i(0) = i (`RoadWalls3Law.law_phi` [Lean, N:walls3-law]) |

**The law for the walls of order 3** [Lean, no hypotheses, N:walls3-law]. Let i = φ_ζ(x) be the number of a wall w(i), with 0 < ζ < i and x < i, and L the least point that is ≤₁ w(i). Then w(i) = L·ω^ζ + L·ζ + w(e) + w(d), where e and d are the last exponents in the Cantor normal forms of ζ and x, 0 for ζ = 0 or x = 0 (`law_phi`). Between two strongly critical numbers g < g′ the point L is w(g)·i for every epsilon number i (`kappa_between`), so the walls there are explicit, given w(g) (`law_between`). Below Γ₀ nothing is open (`law_explicit`).

Not settled by this: the walls whose numbers are strongly critical, above C (only w(i) ≥ L·ω^i, `critical_lower`); a description of R₃ up to its core; and any program that compares patterns of order 3.

**Read first.** N:walls3-cover-row, section 2, the proof; N:integrate-dot-walls3, sections 2 to 4; N:first-roof, section 3; N:integrate-dot-2-walls, section 2; A-R1602 and A-R1611 for equivalent and sufficient forms; N:walls3-matrices, why the matrices of Bashicu do not describe the values.

**Unchecked or too strong.** "Finite arithmetic trace" in Dot's memos means a finite derivation on ordinals; it is no algorithm on notations. A program that compares patterns exists only for values below T·ω^ω (A-R2245 to 2251).
