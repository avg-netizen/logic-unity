# CROSS-ROOT and unrestricted tapes: the full state

This text comes from ROADMAP.md at commit be03e77 (23 December 2026), where it was one row of a table; it was moved here on the same day and cut into items at its full stops and semicolons. ROADMAP.md keeps a short form. Paths start at the root of the repository. Bold that opens in one item may close in a later one. Corrected after the move: the date of the state and the list of audits; the notes on "uninscribed steps" and "two cuts"; the bases of `CompositeInput`; the condition for an upper bound for R.

## CROSS-ROOT: target and state

- A partial computable map taking a tape P alone, halting whenever P is valid of rank α < H, and returning an accepted name for α.
- **Open.
- Exact statement: `MainQuestion` (one `Partrec` function in mathlib's sense, for all valid tapes with a rank below H; it and the main results also stand in `RoadCrossRootPlainMain` with mathlib and plain definitions only, `mainQuestion_iff`, `mainResults`; further results in `RoadCrossRootPlainMore`, `moreResults`; computing with names in `RoadCrossRootPlainArith`, `arithResults`; two addresses of one root, when their comparison is right and where it is wrong, in `RoadCrossRootPlainRoot`, `rootResults`; runs and fast-growing functions, numbers of names, the joint class, names at other bases: `runResults`, `countResults`, `jointResults`, `baseResults`; without a plain statement on purpose, among others: `covP`, `fit_iff`, `sound_compare` and the three programs of section 6 of the exposition; first reading: `lanes/main/cross-root/START-HERE.md`);
- the case of the class `NamedC tabS`, which contains `OrdK`, is a theorem (`names_named`, `names_ordK`), and membership in `OrdK`, `OrdC`, `OrdW` and `OrdA` has a partial recursive test that halts on every valid tape with a rank (`ordK_test`, `ordC_test`, `ordW_test`, `ordA_test`);
- one partial recursive comparison of ranks is never wrong and halts exactly on the pairs `Comparable` (`compare_ranks`), among them all pairs of `OrdW` and of `OrdK`;
- it does not halt on all pairs of `OrdC` or `OrdA` (`GeminiCrossRootCompareGap.not_compareA`, second reader N:check-compare-gap; a tape of `OrdC` with 19 rows gets no answer); whether another program does is `NamesC`, `NamesA`, open; these two are equivalent (`namesA_iff_namesC`, one step by Gemini, no second reader yet), and equivalent to the question for `OrdB` (`namesB_iff_namesC`, no second reader yet); a further operation needs one lemma, `OpOk` (`names_with_iff`);
- there are valid tapes with a known rank outside `OrdA`, one with 7 rows and the rank ω^(ω³) (`sevenT_spec`; a name: `seven_name`; the reason: `cube_only_tape`; it is in the larger class `OrdB`, which has a test and, on a part, a program for names: `ordB_test`, `namesF_right`, no second reader yet; the class `OrdE`, with closing rows after any word of steps, contains `OrdB` and `farQ` and has a test too: `ordB_sub`, `known_in`, `ordE_test`; it has names if and only if `OrdC` has and a program does the epsilon steps on names: `ordE_iff`; no second reader yet), and calls lead out of `OrdA` (`call_out`, `farQ_spec`); all calls of a block of `OrdE` that ends with a self-power or a closing row stay in `OrdE` (`last_calls`, no second reader yet), and whether some other call leads out of `OrdE` is open; a candidate with 24 rows: `insT_spec` [Lean].
- Paragraph by paragraph, with limits: `lanes/main/cross-root/LOG.md`.
- State 23 December 14:00 CST (parts 1 to 4 were written at 01:40, part 5 at 06:15, with additions until 14:00), all [Lean], modules `RoadCrossRoot…`;
- hypotheses and limits in the notes `lanes/main/agents-2026-12-2{2,3}/…/NOTE.md` and in the audits (`claims-audit` to `claims-audit-4`, `audit-5` to `audit-18` except `audit-10`, in `lanes/main/agents-2026-12-23/`).**
- **(1) Names that run, by class.** Mixed tapes (Codex, A-R2404–A-R2422): least-root names (`transMixed`).
- `CompositeInput` (sums, ω-pointers, unary calls, blocks below ε_(ω^ω)): `nameC` halts and is sound (`Compose*`);
- the same at every supported base (`BasesName`), with block steps for x < F 0 (from a name of F 0) and in bands from C on (`BasesExt`), and ω^x, products and powers exactly on the closure of a table of epsilon numbers (`BasesPower`, `BasesTimes`).
- Limit tapes: closing rows over a one-function word over a Mixed-recognized base (`Inc*`, `Walk*`);
- `transFirst` misses a valid limit tape (`LimitMissed`).
- Every limit law extends to sums, ω-pointers and unary calls, so a clause on *prime* limit tapes would suffice (`Joint*`).
- Described tapes: rows over words of inscribed steps whose parts and letters have expression values fine at the stage (`Gen*`, `Mix*`, `Tree*`);
- tapes that reach no transient call (`DotCrossRootJunk*`, `DotCrossRootGapAll`).
- These programs return a name for large budgets;
- the budgets are not computed.
- **(2) The recursive class** (trees, steps, words; `Tree*`): every closing or smallest interior row over any word of described steps.
- Membership is decidable, the leaf budget is a function of the number of rows, and two tapes are compared without a budget (`LeafTree`, `LeafRun`);
- the bound is of no practical use.
- Exactly known: the descriptions and ranks of the class (`UniqImage`: `attained_iff`, `class_ranks`);
- a canonical tape inside the class, equal iff the ranks are (`UniqTotal`: `canonF`), not of least length;
- when the older `canonG` stays inside (`UniqStay`);
- the needed word constructors, two minimal sets of seven (`PureMin`: `enough_iff`);
- when two words or two trees have the same rows (`WqoRead`, `WqoForm`; normal form of word forms: `WqoCanon`).
- `Tr.le` is a well-quasi-order on trees, monotone for the ranks (`Wqo{Order,Kruskal,Mono}`);
- `cov` is a decidable one on the tapes of the class (`WqoTape`).
- **(3) The joint class.** `OrdZ` = closure of the recursive class, the tapes without transient calls and the assembled blocks under isolated sums, ω-pointers and unary calls.
- On valid ranked tapes membership is decidable by a search that halts, and comparison on the class is total and exact without budgets (`LeafAsk`, `LeafHalt`, `LeafSame`);
- no bound for the search depth is computed (a four-row tape makes 376 calls).
- The class of the names, `JointInput WideZ`, is larger (`LeafOut`);
- `OrdK` adds the chain cones and the assembled terms and has decision on valid ranked tapes, names and comparison (`LeafJoin`).
- What is left is `RestK`: limit rows over chain bases, at the own position or over the reading segment;
- compared at ranks below H; decided, for all tapes, by a function that is `Computable` (`GeminiCrossRootRestDecided.restK_computable`, by Gemini, second reader N:integrate-gemini-1); so membership in `OrdR` has a partial recursive test that halts on valid tapes with a rank (`ordR_test`, same module).
- **(4) Ranks of rows into closed words** over a word with amount β: a cut in the last closed word gives β·ω^ω (`Ptr*`), a letter of rank b gives β·b (`Over*`), a cut inside d ≥ 2 closed starts gives a tower of d letters ω (`High*`, `Any*`);
- any list of rows has a computed exponent, a lexicographic order and one shortest list (`SameExp`, `SameRank`, `SameLex`, `SameShort`).
- **(5) Since then (23 December, 06:15 CST; readable account of everything: `lanes/main/cross-root/EXPOSITION.md`, table of all classes in its section 4).** The rules of the rank in plain words, proved equal to the library's rank on valid tapes (`PlainRank`: `plainRank_iff`), and answer theorems in these terms for the classes (`PlainTrees`, `PlainAnswers`).
- Larger classes, all decidable on valid ranked tapes: `OrdP` (closed under +, ·, power by programs; `Ops{Block,Class,Closed}`), `OrdW` (wider letters and parts, new epsilon numbers against the recursive class and `OrdP`, exact ranks; `WqoW*`, `WqoX*`, reader that runs `WqoY*`), `OrdC` ⊇ `OrdP`, `OrdK` (`OpsCone`), `OrdA` ⊇ `OrdW`, `OrdC` (`WqoYall`).
- The ranks of `OrdK`, `OrdC` and `OrdA` are exactly the ordinals below `height εF` (`ordK_ranks`, `ordC_ranks`, `ordA_ranks`).
- Each such ordinal has exactly one canonical name (`canon_all`);
- on names: sum, x·ω, subtraction, parts, natural sum, division (`Ops{Nam,Law,Part,Nsum,Quot}`), fundamental sequences from the calls with Bachmann's property, Hardy and fast-growing functions (`Ops{Fund,Hardy}`).
- The run of a tape in the cone of a root ends at the Hardy function of its rank, along the sequences of that cone, if only rule 3 raises the counter (`OpsConeRun`: `run_hardy`).
- Least length: `canonS` is shortest in the recursive class (`canonS_shortest`);
- `OrdZ` has a tape with 2m+7 rows at rank ε_(2m), m > 0, where the recursive class, which has tapes of this rank (`class_ranks`), needs exactly 4m+6 (`UniqBack`: `eps_joint`; `UniqGap`: `class_least`, `shorter_both`);
- so the difference has no bound (`joint_gap_both`).
- (`joint_gap` alone does not say this: it leaves open whether the class has a tape of the rank.) Polynomial bounds on calls and on the steps of two loops of the reader, not on time (`FastWalk`, `WqoTb`).
- Not reached: a program from every tape of `OrdC` or `OrdA` to a name;
- on the way through a table it needs a program that lists blocks, with the ε-jump in the cone, for all epsilon numbers below H; the blocks exist in the cone (`eps_block_in_cone`), and with their ε-jump below φ(ω,φ(ω,0)) and from C on; from φ(ω,φ(ω,0)) on and below C both this and the program are missing (`tabTrans_spec`, by Gemini, second reader N:integrate-gemini-4).
- **Open:** prime tapes that reach a transient call and are not described;
- ω-pointers over unstable or non-isolated bodies, uninscribed steps of stage ≥ 1, parts of rank below C (partial results of Dot and Gemini; for the pointers Gemini reports the rank of one tape, `mstar`, filed as `GeminiCrossRootMstar`, not checked, no open item depends on it, N:check-lower-bounds; for a family of non-isolated bodies with `mstar` in it the pointer has the rank a·ω, a the rank of the body, `GeminiCrossRootOmegaNonIsolated.omegaPointer_crossing_word_spec` [Lean, by Gemini, second reader N:integrate-gemini-2]; for the uninscribed steps Gemini reports a complete one, filed as `GeminiCrossRootUninscribedSteps`, not checked; no open item depends on it, N:check-uninscribed: `lanes/main/BLOCKED-OPUS56.md`, entry 9);
- constructors for rows to intermediate starts and for rows alternating between two cuts (Gemini reports a result on two different cuts in one word, filed as `GeminiCrossRootTwoCuts`, not checked; no open item depends on it, N:check-uninscribed: entry 10 there);
- the remaining epsilon numbers below C in the table (from φ(ω,φ(ω,0)) on, N:integrate-gemini-4), so ω^x on all names;
- names over unrelated bases;
- tapes without a rank;
- useful running times.
- For held targets see the claims folder;
- for targets not to be given to Opus 5.6 see `lanes/main/BLOCKED-OPUS56.md`.

## Stage 2c, unrestricted tapes: has

- Validity decidable;
- ranks for every valid tape from a rank map (A-R1839) or a normal measure;
- same-root comparison for a valid ranked root whose cone has finitely many unstable tapes (stable roots: A-R2022; the rest: `tame_compare`; the condition has a primitive recursive test, `tameB_spec`, `tameP_pr`; it is sufficient, not necessary; `fit_iff` reduces the exact condition to the scan between any two calls of each unstable limit tape that is reached, and no test for it is known; a second comparison `ncmp` is never wrong at a valid ranked root, but does not always answer, `ncmp_sound`, `four_no_answer` if `rootF 4` has a rank, as under a normal measure), with the canonical names and the order isomorphism (`Tried.exact`, `Tried.iso`);
- wrong as it stands for some other roots [Lean, `stable_needed`: six rows; with five rows exactly two roots, if they have a rank, `five_iff`, and they have one under a normal measure or a nontrivial rank embedding, `least_five_measure`, `least_five_rank`];
- under total F, the finite list of all pointwise-minimal charts [Lean, `RealizeTapeFront.exact_front`];
- names with comparison on the class `CompositeInput`, at the epsilon base (A-R2419, 2420) and at every supported base (`BasesName`).

## Stage 2c, unrestricted tapes: lacks

- A comparison across roots for every valid tape below H (a limit rule covers a large syntactic class but the full question is not a finite list of lemmas, see CROSS-ROOT);
- names that run for all of them (walks with cuts run for the recognized Mixed language, `transMixedR`; sums and ×ω of names run, `addR`, `timesOmegaR`; on `CompositeInput` and `AllW` they run, `nameR`; on `NamedC tabS`, so on `OrdK`, as one partial recursive function, `names_named`, `names_ordK`);
- a structural WQO, monotone for the rank, beyond the class `OrdE` (on `OrdE`, which contains `OrdB`: `covE_wqo`, `covE_rank`, with a general condition for further operations, `WqoE.Mon` [Lean, N:wqo-larger, no second reader yet]; on `OrdA`: `covA_wqo`, `covA_rank`, an embedding of the trees that a parser reads from the tapes [Lean, by Gemini, second reader N:integrate-gemini-2]; on `OrdP` and `OrdW`: `covP_wqo`, `covW_wqo`; on `OrdP` one relation contains both, `covL_joins` [Lean]) and beyond C for tapes reached from the chain bases (below each θ < C a decided relation on the rows, monotone for the rank: `nest_rank`, `nest_wqo` [Lean]; for all ranks below C together it has an infinite antichain, `nest_antichain`, `names_antichain`; a wider relation is monotone there, for tapes if the second one has no row `V`, `lift_rank`, for names without a condition, `liftC_ord`, and is a WQO on all names below C, `names_wqo`, by a gap theorem for finite trees with edge labels in ℕ ∪ {⊤}, `gap_thm` [Lean], a case of Kříž's theorem of 1989 as later texts report it (the paper itself was not compared); the general form, labels in any well-order and branches kept apart, is `gap_rows`, as a file over mathlib alone `TreeGap.gap_theorem` (`RoadCrossRootTreeGap`) [Lean]; without a bound for the rank and with rows `V` the relation is still a WQO, `lift_wqo_all`, and below C its only pairs against the rank are the steps `VStep`, `lift_rank_V` [Lean]; whether that holds from C on is open, `LiftOrd` would give it; a relation that is monotone there by construction is `RelA`; outside the chain cones the same way of reading the rows still gives a decidable WQO on all valid tapes, but it is not monotone, already for tapes of `OrdZ` with four rows, `stackGapRowRel_wqo`, `ordZ_pairA_fails`, `ordZ_pairB_fails` [Lean, by Gemini, second reader N:check-row-order]; this does not exclude other orders);
- canonical witnesses among all tapes (among those reached from the chain bases every rank below H has a computed tape with the least number of rows, `rowsC_least` [Lean]);
- an upper bound for R without a measure or I3, or one with a notation (under a normal measure all valid ranks lie below the countable ordinal `posStageOneI`, `ranks_below_posStageOneI` [Lean]).
- **Under total Laver F (`Leveled`; it follows from I3) some valid tape has no pointwise-least unlabelled chart** [Lean, `Counter.no_least`, `rank_no_least`; A-R1806, 1837].
