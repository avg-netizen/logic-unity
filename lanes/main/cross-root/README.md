# CROSS-ROOT: which module answers which question

For readers who have not followed the work. **For a first hour: [`START-HERE.md`](START-HERE.md).** **An account in words, with examples: [`EXPOSITION.md`](EXPOSITION.md), a main text of seven sections and appendices A to F with the long definitions and tables.** For the theorems, start with `lean/LogicUnity/CrossRepo/RoadCrossRootMain.lean`: with one import it gives
85 main theorems, each with all its hypotheses and a sentence in plain words, in four files: `RoadCrossRootMainClass`, `RoadCrossRootMainJoint`, `RoadCrossRootMainNames`, `RoadCrossRootMainMore`. Its proofs only apply the theorems named in them. It imports the modules behind these theorems; not the tool, `FastWalk`, `Ops{SlowEx,Tab}`, `OpsCount{Form,Loose}`, `WqoE{wide,ex,gap}`, `Plain{Ops,Names,Levels,Blocks,Trees,Leaves,Read,Written,Classes,Answers,Wit,WitRun,WitLimit,WitSlow}`, and some modules of examples and earlier programs. This page says where the proofs are. What was proved
when, and what each result does not cover, is in `LOG.md` (long); the open questions are in the CROSS-ROOT row of `ROADMAP.md`.

15 more are in `RoadCrossRootMainOrder`, which imports `Main` and `MainComp` and is not imported by `Main`: orders read from the rows, one covering for `OrdP`, inclusions and closure of the classes, two names of one root, known cases of the main question.

**The question.** A tape is a list of rows, and a valid tape can have an ordinal as its rank. Wanted is a program that takes the tape alone and returns a
name of its rank. This is solved for the classes below, not for all valid ranked tapes.

**To ask about a single tape:** `lanes/main/agents-2026-12-23/tape-tool/tape.sh`, with one example for each question in its `README.md`. It prints class (up to `OrdA`), rank or name, canonical tape; the comparison, sum, product and power
of two tapes; a tape for a typed rank; the calls, the fundamental sequence and the length of the run. Every printed answer has a theorem (`More.answer_means` in `RoadCrossRootToolMore`; list in `ANSWERS.md` there); reading and writing text is not proved.
Further modules: `RoadCrossRootTool`, `RoadCrossRootToolTerm`, `RoadCrossRootToolRun`, `RoadCrossRootToolWide`; front end `RoadCrossRootToolMain`.

Module names are short: `LeafRun` is `lean/LogicUnity/CrossRepo/RoadCrossRootLeafRun.lean`. Names in brackets are from `RoadCrossRootMain`.
"Existence" means that the theorem gives no program.

## Tapes and ranks

| Question | Module | In Main |
|---|---|---|
| Do the definitions in words in section 1 of `EXPOSITION.md` give the rank of the library? | `Plain` (the definitions, without those of the library), `PlainRank` (`valid_iff` on all tapes; `call_eq`, `plainRank_iff` on valid tapes; `invalid_differs`: not on all tapes) | `rank_of_text` |
| Do the sum and the ω-pointer of section 1 have the stated ranks, with "stable" and "isolated" as worded? | `PlainOps` (`sum_rank`, `pointer_rank`; `stable_iff`, `stable_self` on valid tapes, `isolated_iff`) | |
| Do the definitions in words of the class `OrdZ` and of the assembled blocks agree with the library, and is the answer of the program the rank of section 1? | `PlainBlocks` (`assembled_iff`, `joint_iff`; `joint_answer`, `joint_right`; the recursive class enters as `TreeBase`) | |
| What are the rows and amounts of the trees and words of appendix B? | `PlainTrees` (one theorem for each line of the tables, `row_isSome`, `row_rank`, `other_ins`; `class_answer`); syntax and descriptions are those of the library. `PlainLeaves` (`leaf_iff`, `small_iff`: assembled blocks as leaves and small blocks). | |
| What are the leaves of appendix B that `describe` reads, and the leaves `src`, in rows? | `PlainRead` (`written_iff`, `computed_iff`, `leaves_iff`: together with the assembled blocks whose rank is an epsilon number these are all leaves with a description; `computed_rank`) | |
| What is the rank of a block that `describe` reads, by a rule on its rows? | `PlainWritten` (`Adds`, `WRank`: the rules; `written_rank`: the value that `describe` computes; `wrank_iff`: the rank of section 1; `adds_closed`, `adds_first`, `adds_example`) | |
| Do the definitions in words of `OrdP`, `OrdK` (with its further blocks) and `OrdC` agree with the library? | `PlainClasses` (`classP_iff`, `classK_iff`, `classC_iff`; `further_iff`, `blocksP_iff`, `blocksC_iff`; the recursive class enters as `TreeBase`) | |
| What do the programs answer on these three classes, for the rank of section 1? | `PlainAnswers` (`classP_answer`, `classP_right`, `classP_compare`; `classK_answer`, `classK_right`, `classK_compare`; for `OrdC` only `classC_rank`, `classC_search`, `named_spec`, `classC_compare` and the exact domain `classC_compare_iff`) | |
| Do the chain T_n, the height H and the names of section 4 agree with the library? | `PlainNames` (`T_eq`, `H_lub`, `names_eq`, `names_iff`), `PlainLevels` (`levels_unique`, `stages_eq`: the clauses for G[p,q] and F_n have one solution; `T_first`: the rank of T_n) | |
| What are the main question and the main results, from mathlib and plain definitions only? | `PlainMain` (the statements: `MainQuestion`, `MainResults`), `PlainMainProof` (`mainQuestion_iff`: the question of the library, open; `mainResults`), `PlainMainTrees` (trees, jumps and words, and the wider trees of `OrdW`, with ordinals in place of descriptions), agreement `PlainMainTreesFrom` (`recBlock_iff`, `tree_rank`), `PlainMainWideProof` (`wideBlock_iff`, `wide_rank`) | |
| Which further results are stated from mathlib and plain definitions only? | `PlainMore` (the statements, all together `MoreResults`), `PlainMoreProof` (`moreResults`); agreement: `PlainMoreRows` (the tree theorem; the wider order read from the rows, `embeds_iff`), `PlainMoreLeast` (least number of rows among tapes reached from the chain, `leastComputed`), `PlainMoreClass` (canonical and shortest tapes of the recursive class, `canonical_eq`, `canonF_computable`), `PlainMoreCover` (`covered_iff` for `covL`; tapes outside `OrdA`) | |
| Which results on computing with names are stated from mathlib and plain definitions only? | `PlainArith` (the statements, all together `ArithResults`), `PlainArithProof` (`arithResults`); proofs: `PlainArithNames` (test, comparison, canonical names, arithmetic; `settle_program`), `PlainArithSeq` (`entry_iff`: the plain entry x[n] is `fs`; Hardy functions), `PlainArithTerm` (product and power on terms of `OrdW`, the covering, as computable functions), `PlainArithCover` (`narrow_iff` for `covW`; operations on tapes; ranks of the recursive class) | |

## The recursive class

A tape `stem ++ U` is in the class if `U` is the list of rows of a tree with a description. Trees, steps and words are defined in `TreeSyn`.

| Question | Module | In Main |
|---|---|---|
| Is a tape in the class, and what is its rank? | `LeafRun` (program `descT`; the budget is computed in `LeafTree`) | `class_decided`, `class_rank` |
| Which of two tapes of the class has the larger rank? | `LeafRun` (`cmpT`) | `class_compared` |
| Is there one canonical tape for each rank of the class? | `UniqTotal` (`canonF`) | `canonical_total`, `canonical_sound`, `canonical_unique` |
| How short can a tape of a given rank be? | `UniqForm` (`canonS`), `UniqSrc` (`canonS_shortest`): shortest among all tapes of the class with its rank; tapes outside the class are not covered. | `shortest_total`, `shortest_sound`, `shortest_in_class` |
| Are there shorter tapes outside the class? | `UniqHalf` (`half_nat`, `seed_shorter`): yes, for some ranks; `UniqFar` (`short_not_class`): a tape of rank `ε_f`, `f < ω^ω`, with fewer rows than the class needs is outside the class. `UniqNear` (`family_eps`): not inside the cones of the chains, for ranks `ε_f`, `f < ω^ω`. `UniqBack` (`eps_joint`): `OrdZ` has shorter tapes for every rank `ε_n`, `n ≥ 1`, and for `ε₀` (`seed_joint`); `UniqGap`: with a tape of the class at the same rank, the difference has no bound (`shorter_both` for all valid tapes, `joint_gap_both` for `OrdZ`); `class_least`: the least number of rows in the class occurs. Rows that move a segment, and more ranks: `UniqMove` (`move_joint`), `UniqTall` (`Saves`, `digits_save`, `terms_save`, `tower_joint`), `UniqRange` (`low_save`: every `ε_f`, `f < ω^ω`, except `f = ω, ω^2`; `tower_gap`). No lower bound for `OrdZ`. | `shorter_outside`, `shorter_both` |
| How short can a tape outside the class be? | Only for valid tapes, stable without their last row, that lead by calls with one result to a flat tape of the class (`class_flat`: at every rank `ε_f` of the class a shortest tape is flat): `UniqCalls` (`calls_bound`, `call_bound`: how many rows such calls can add), `UniqTwice` (`calls_third`: at least a third of the rows of the class; `one_exact`: at `ε_(2m-1)` and one call away exactly `2m+5`). Nothing on other tapes; note `lanes/main/agents-2026-12-23/lower-bound/NOTE.md` | `flat_least`, `lower_third`, `lower_one` |
| Is there a quicker program for `descT`? | `WqoTrb` (`rdB`, `rdB_eq`): the quickest so far [computation: on the tapes of `agents-2026-12-23/tool-3/scratch/probe1.log`, `probe2.log`], with bounds on its literal tests (`tbsOf_calls`, `litAll_calls`). Earlier: `FastRead` (`readD`, `readD_calls`), `FastAll` (`readD'`, `totalE_calls`). `FastWalk` (`readW`, `totalW_calls`) also counts the steps of the two walks inside a literal test, over `FastShape`, `FastShift`, `FastTape`, `FastMove`, `FastCone`. All bounds are on calls and steps, not on time. | `reader_same`, `reader_calls`, `reader_all_calls`, `reader_tables` |
| Which tree belongs to a tape? | `WqoTrb` (`treeB`, `treeB_iff`, `treeB_spec`), with the builder in `WqoMk2` and the tables in `WqoTb`. Earlier: `WqoMkt` (`treeOf`, `treeOf_iff`), `WqoMkw`, `WqoAsk`. | `tree_of_tape` |
| Can the class be tested on the normal form? | `WqoClass` (`cl_iff`, `class_iff`; `clQ` with a budget is right when it says yes, `clQ_tree`), examples in `WqoClassEx` | |
| Which ranks and descriptions occur in the class? | `UniqImage` (`class_ranks`, `attained_iff`) | |
| When does the simpler writer `tapeD` stay in the class? | `UniqStay`; an example where `canonG` leaves it: `UniqOut` | |
| Does every infinite sequence of tapes contain a tape covered by a later one? | `WqoTape` (`cov`); for trees `WqoKruskal`, `WqoMono` | `class_wqo`, `cover_rank` |
| Is there a finer order on tapes that also looks at the normal form? | `WqoFine` (`covF`), examples in `WqoNormalEx` | `finer_wqo`, `finer_order` |
| The same covering on `OrdZ`, `OrdP`, `OrdW`? Can it be read off the rows? | `WqoVcls` (`covP`, `covZ`), `WqoVwide` (`covW`), terms in `WqoVemb`, `WqoVpts`; antichains `WqoVanti`; rows `WqoVpre` (`prefix_forces`), below ε₀ `WqoVrow` (`covP_rows`); `covP` and `covW` differ on `OrdP`: `WqoVboth` (`both_low`, `onlyW`, `onlyP`); one relation that contains both: `covL` in `WqoLow` (`covL_wqo`), `WqoZtree` (`covL_joins`), compared in `WqoZlow` (`covL_low`, `covL_below`, `nest_covL`) | |
| How much of the embedding of trees can a relation on tapes keep? | `WqoForce`, examples in `WqoTapeEx` | |
| When do two words have the same rows? | `WqoRead`, canonical form in `WqoCanon`, examples in `WqoReadEx` | `words_unique` |
| When do two trees have the same rows? What can be read off the rows alone? | `WqoForm`; the computed normal form `nfT` in `WqoNormal` | `trees_unique`, `normal_form_rows`, `trees_share_form` |
| Which markers and amounts can the words of a tape have? | `WqoAns` (`marker_forced`, `amount_rows`, `Co.amount_iff`) | `markers_forced`, `amount_unique` |
| Which constructors of words are needed? | `PureMin` (existence) | `constructors_needed` |
| Which trees can be written without `ptr`, `nst`, `hi`? | `PureIff`, `PureNot` (existence); `hi` is needed with every number: `PureAll` | |
| What if the letters of a word may be blocks of other ranks? | A wider class, for one block over the stem: syntax `WqoWsy`, ranks `WqoWbl` (`Bl.reads`), terms `WqoWtm`, `WqoWar`, `WqoWix`. Some of its ranks are ranks neither of the recursive class nor of `OrdP`: `WqoWnew` (`not_closed`, `letter_new`), `WqoWex`; `OrdK` has every ordinal below the height, `ordK_ranks`. Its ranks exactly: `WqoWatt`, `WqoWwri` (`image_iff`, `wide_blocks`), as ω^e for the normal terms e that pass a test. Unique reading: `WqoWrd`. Decidable by a finite search, `WqoWdec` (`rdX_iff`), of no practical use; the same answers from the rows, by a program that runs: `WqoYprog` to `WqoYrun` (`rdF_eq`). A class with the tapes of `OrdW` and `OrdC`: `WqoYall` (`OrdA`) | |

## The joint class

`OrdZ` (defined in `TreeOrd`) is the closure of the recursive class, the assembled blocks (`Assembled U x`) and the valid clear tapes (`Clear`) under sums of a
stable left part and an isolated right part, ω-pointers over non-empty stable isolated bodies, and unary calls backwards to valid tapes.
`OrdK` (`LeafJoin`) is larger.

| Question | Module | In Main |
|---|---|---|
| Is a valid ranked tape in `OrdZ`? Which of two has the larger rank? | `LeafSame`; the halting search is in `LeafAsk`, `LeafHalt` | `ordZ_search_ends`, `ordZ_search_yes`, `ordZ_search_no`, `ordZ_compared` |
| How long are the chains of calls? | `LeafChain`, an example in `LeafLong` | |
| The same questions for `OrdK`, and a name of the rank | `LeafJoin` | `ordZ_in_ordK`, `ordK_search_ends`, `ordK_search_right`, `ordK_named`, `ordK_compared` |
| Which ranks occur in `OrdZ`? | `OpsTape` (`ordZ_ranks`), terms in `OpsTerm`, decided by `inzB` in `OpsCanon` | `ordZ_rank_set` |
| Is there a tape for every term? | `OpsTape` (`tapeZ_rank`), also for ranks that do not occur in `OrdZ` | `term_written` |
| Is there one canonical tape for each rank of `OrdZ`? | `OpsCanon` (`canonZ`); not always the shortest (`four_short` in `OpsEx`) | `canonZ_sound`, `canonZ_unique` |
| Sum, product and power of two tapes | `OpsArith` (`plusZ`, `mulZ`, `powZ`): tapes for all pairs; the sum stays in `OrdZ`, product and power not always | `arithmetic`, `arithmetic_in`, `product_rank`, `power_rank` |
| Is there a class closed under products and powers? | `OrdP` in `OpsClass`, over the blocks of `OpsBlock`; it contains `OrdZ`. Canonical tape and arithmetic without a condition: `OpsClosed`. Neither of `OrdP`, `OrdK` contains the other: `OpsPlace` (`ordP_ordK`). Its ranks: `ordP_ranks`, and as a least set `rankP_is_least` in `OpsFacts`. The block reader with a table: `OpsTab` (`expY_eq`, `expY_calls`). | `ordP_rank_set`, `ordP_least`, `ordP_arithmetic` |
| Is there one class for `OrdP` and `OrdK`? | `OrdC` in `OpsCone`; decided on valid ranked tapes (`decOrdC`). Its ranks, and those of `OrdK`, are the ordinals below the height (`ordC_ranks`, `ordK_ranks`). It is larger than the union: `OpsNew` (`newT_spec`). Names relative to a table of epsilon numbers: `OpsNames` (`nameCl_sound`); a comparison with its exact domain: `OpsMeet` (`cmpC_iff`). | `ordK_rank_set` |
| Is there one canonical name for each ordinal below the height, and one canonical tape for each rank of `OrdK`? | `OpsUnique` (`canon_all`, `canonK_iff`). `canonK` takes a proof of `OrdK P`, and is another choice than `canonZ` | `canonical_name` |
| Sum, x·n, x·ω, left subtraction, predecessor, and the test zero/successor/limit, on canonical names and on tapes of `OrdK` | `OpsNam` (`ordIso`, `ord_add`, `ord_mulW`, `ord_sub`, `kindC_spec`), laws in `OpsLaw`, on tapes with a proof of `OrdK P`: `OpsNamTape` (`sumK_spec`, `omegaK_spec`, `subK_spec`, `kindK_spec`). They always answer; no bound on time | `names_are_ordinals` |
| Additive parts, natural sum, left multiplication and division by ω and by n > 0, on canonical names and on tapes of `OrdK` | `OpsPart` (`parts_unique`, `lt_cnt`), `OpsNsum` (`ord_nsum`), `OpsQuot` (`divW_unique`, `divN_unique`), on tapes with a proof of `OrdK P`: `OpsPartTape` (`partsK_unique`, `nsumK_spec`) | |
| What is the rank of finitely many tapes together, and how long can they run with one counter? | `BasesDuoRank` (`pair_call`, `pair_drop`, `pair_all`, `list_call`: natural sums), `BasesHsum`, `BasesNsumRun` (`left_first`, `fs_indec`), `BasesPlay` (`play_greatest`: the greatest final counter is `H_s(k)`) | |
| What is the least final counter of several tapes? What if a step puts back at most b calls, or k+1 copies? | `BasesLeast` (`play_least`, `least_total`, `least_copies`, `least_omega`; `greedy_least`, on tapes `WqoPlay`: `greedy_tapes`), `BasesCutB` (`cutB_call`, `cutB_call_one`), `BasesHydra` (`hydT_greatest`, `hyd_between`) | |
| What are the fundamental sequences of names, and the Hardy and fast-growing functions along them? | `OpsFund` (`fs_strict`, `fs_lub`, `bachmann`; `fs_any`: every limit tape of the rank in a chain cone gives the same sequence, not every tape of `OrdK`: `two_seqs` in `OpsFundEx`), sums in `OpsFundSum` (`fs_add`, `fs_add_all`), `OpsHardy` (`hardy_strict`, `hardy_lt`, `hardy_add`, `fast_lt`) | `sequence_sup`, `sequence_of_tape`, `sequence_bachmann` |
| What are these sequences at epsilon numbers, and what are the calls of a canonical tape? | calls of canonical tapes: `WqoEcall`, `WqoEdesc` (`seqE_call`), `WqoEterm` (`seqD_call`, `seqZ_call`: a program from terms to terms, `seqZ_none`); `fs`: `WqoEname` (`fs_eps0`, `Frame.lim`, `Frame.succ`, `fs_eps_low` below `ω^ω`, `fs_eps_ww`, `fs_eps_up` above the fixed points `z_m` of ε, up to the next one, which is not `z_(m+1)`: `fix_between` in `WqoEgap`); calls outside the classes: `WqoEex` (`seed_out`, `core_om`, `point_om`). `fs` at `ε_x` below the first fixed point `ζ_0` of ε (`ζ_0 < C`): `WqoFzeta` (`fs_eps_succ`, `eps_rule_iff`: exactly where `ε_x[n] = ε_(x[n])` holds, `fs_eps_drop`, `fs_eps_jump`), the index as a program on names `WqoFprog` (`shiftIx_ord`), the same law over any base `FreeBase` in `WqoFwalk`, with bases at `ζ_0`, `ζ_1`. Open: `ε_x` for `ζ_2 < x < C`, the fixed points, and the points `S_i` | `sequence_eps0`, `sequence_eps_low`, `sequence_eps_ww` |
| **What is open, as exact statements?** | `MainOpen` (`MainQuestion`, `AllRanked`, `FourExact`, `CompareC`, `CompareA`, `RestDecided`, `BlocksAbove`, `DepthByRows`, `LeastAll`, `LeastEps0`, `ThirdAll` and others, with the known cases) and `WqoOpen` (`SuccAll`, `BasesBelow`, `FixedBelow`; proved there: `fs_fixed_three`, `core_entries`, `no_base_core`). Definitions of type `Prop`, not theorems. The two files can be imported together | |
| Are the programs computable in the sense of mathlib, so that the known cases are cases of the main question? | Yes: `MainComp` (`names_named : Names (NamedC tabS)`, `names_ordK`, `names_right`; `treeBase_computable`, `runP_partrec`, `ordK_test`, `ordC_test`; `depth_ranked`), over `MainComp{Core,Tac,Lib,Raw,Type,Rec,Tree,More,Hand}` and the generated files `MainComp{Tab,Syn,Read,Name,Search}`. Not done: the test for `OrdA` | |
| The same on tapes in the cone of any root, and how long does a tape run? | `OpsConeRun` (`cone_system`, `run_hardy`, `run_between`, `run_lt`), over the systems of sequences in `OpsSys`; `OpsRun` (`run_ends` for every ranked tape, `run_sum`, `steps_small`); for the chain cones and the BO root `OpsRunName` (`run_name`, `steps_name`, `full_not_rank`, `bo_runs`) | `run_is_hardy` |
| Slow-growing functions, the rows of the calls, and an upper bound for a run in which every step counts | `OpsSlow` (`gO_lt`, `slowT_eq`, `rows_le_slow`, `rows_call`), on names `OpsSlowName` (`slow_add`, `slow_mulW`), examples `OpsSlowEx` (`rows_not_value`) and `PlainWitSlow`; for any root relative to a bound for stretches `OpsUpper` (`run_upper`), explicit in the chain cones `OpsStretch`, `OpsChainRun` (`stretch_chain`, `run_chain_name`) | `run_between_names` |
| How do names, sequences and fast-growing functions below ε₀ compare with mathlib's `ONote`? | `OpsNoteLaw` (`noteIso`, `fs_note`, `fs_www`), `OpsNoteFast` (`fast_between`, `fast_finite`), runs in `OpsNoteRun` (`run_mathlib`, `run_power`, `run_log`); mathlib's sequences as a system in `OpsNote` (`mf_bach`); the shift in `OpsLate`; the calls of literal blocks in `OpsCall`, `OpsBlockCall` | `sequence_mathlib`, `fast_mathlib` |
| What is the least number of rows for a rank, in the chain cones, and what does it say about sequences and functions? | `OpsNorm` (`rowsC`, `leastT`, `rowsC_least`, for all ranks below the height; below `ε_(ω^ω)` from the term: `OpsRows`), laws in `OpsNormLaw` (`rowsC_add`, `rowsC_mulW`, `rowsC_fs`, `norm_le`), over `OpsNormStep`; finitely many names for each number: `OpsNormFin` (`names_card`, `names_least`), `rowsC_max`; from which argument the functions are ordered: `OpsNormLt` (`lt_norm`, `lt_log`) | `rows_least_name`, `order_start`, `sequence_rows` |
| How many ranks need exactly k rows? | `OpsGrowFast` (`numC_fast`), `OpsGrowRate` (`numC_low`, `numC_high`, `numC_early`; `le_e0`, `le_ew`, `ge_e0`), values `OpsGrowValue` (`values_e0`, `values_ew`), recursion `OpsGrowCount`, `OpsGrowPart` (`numC_rec`, `names_part`). Below which rank is the growth exponential? Exactly below C: `OpsEdgeMain` (`growth_iff`, `growth_gap`, `pair_count`, `zeta_count`), over `OpsEdge{Law,Step,Count}` | |
| Is there an order that is read from the rows, without names or terms? | Below C: `OpsNestMain` (`nest_rank`, `nest_wqo` below each `θ < C`, `nest_names`), over `OpsNest{Seq,Map,Law,Step,Wqo,Emb}`; not below C as a whole: `OpsNestAnti`, for names `OpsLiftAnti`; compared with `covP`: `OpsNestCov`. A wider relation: `OpsLiftMain` (`lift_rank`, `liftC_ord`, `noV_needed`); a well-quasi-order on all names below C (`names_wqo`, `WqoGapCone`) and on all tapes of the chain cones (`lift_wqo_all`, `OpsHighWqo`), by the tree theorem `gap_rows` (`WqoGordRow`; first `gap_thm`, `WqoGapMap`). Monotone from C on: open (`LiftOrd`, `OpsHighOrd`) | `embedding_rank`, `embedding_wqo`, `wider_embedding` (in `MainOrder`) |
| Two names of one root: when is the comparison by numbers of rows (A-R2022) right without stability? | Not always: `BasesUnst` (`stable_needed`, `rows_not_rank`). Right if finitely many unstable tapes are reached, with a test and canonical names: `BasesUnstCone` (`tame_iff`, `tame_compare`), `BasesTame` (`Tried.iso`, `tameP_pr`); under a weaker condition: `WqoFit` (`sound_compare`; `fit_not_tame`). For any root, reduced to the calls of unstable limit tapes: `BasesExact` (`fit_iff`); a second comparison that is never wrong but can fail to answer: `BasesExactNew` (`ncmp_sound`, `limR_law`), `BasesExactFive` (`four_no_answer`). At most five rows: `BasesTameFive` (`five_iff`), under a normal measure or a rank embedding `WqoFive`, `WqoFiveRank` (`least_five_measure`, `least_five_rank`). The root `limR`: `BasesTameCount` | |
| Which index has a run at finite exponents, and how long is the longest run for a number of rows? | `OpsIndex` (`run_index`, `run_index_low`, `run_index_all`); `OpsRowNorm` (`rows_entry`, `run_lt_all`); `OpsLongest` (`longest_tower`, `longest_name`; the largest ranks `top_eps0`, `top_low`). "Run" is the counter at the end; only tapes of the chain cones | `run_index_above`, `run_index_below`, `longest_run` |
| Can the hypotheses of these theorems hold, and are the witnesses more than trivial? | `PlainWit` (`above_seed`: attained ranks for `letter_new`, `large_power_ex`, `large_product_ex`), `PlainWitLimit` (targets in the classes of the limit programs), `PlainWitRun` (`run_two_seqs`); table in `lanes/main/agents-2026-12-23/audit-8/NOTE.md` | |
| Is there a class over the wider blocks, and one that also contains `OrdC`? | `OrdW` in `WqoXcls`; it contains `OrdP` (`ordP_ordW`). Its ranks: `WqoXops` (`ordW_ranks`), as a least set `WqoXleast` (`rankW_least`), all of them ranks of `OrdK`: `WqoXlow` (`rankW_ordK`, existence). Arithmetic without a condition, comparison, canonical tapes: `WqoXops`. Neither of `OrdW`, `OrdC` contains the other: `WqoXout` (`ordW_ordC`). Programs that run: `WqoYrun` (`runW_iff`). `OrdA` in `WqoYall` contains both (`ordA_ranks`, `newA_spec`) | `ordW_rank_set`, `ordW_least`, `ordW_arithmetic` |
| Which small valid tapes are in the classes? | `OpsCount` (`tapes_iff`: all valid tapes with a given number of rows), `OpsCountFour`: all with at most three rows are in `OrdZ` (`three_in`); four with four rows are not even in `OrdA` (`four_out`, `least_out`); `four_rows`. `OpsCountStay`: no longer tape over one of the four is in `OrdA` (`outFour_out`), and a test on any beginning with this effect (`stays_out`). `OpsCountOnce`: how many valid tapes there are, up to six rows (`valid_counts`). `OpsCountForm`: the same for beginnings that are not stable, with their completed form (`kept_or`, `holds_out`); `OpsCountLoose`: examples (`loose_out`, `three_fail`). How many of them are in the classes, up to six rows [computation]: `lanes/main/agents-2026-12-23/census/NOTE.md` | `tape_counts`, `outside_least`, `outside_beginning` |
| How do the classes lie to each other? | `OpsCountMap`: the full table for `TreeIn`, `OrdZ`, `OrdP`, `OrdW`, `OrdK`, `OrdC`, `OrdA` (`class_map`), a literal tape for each no (`sep_spec`) and in each of the eleven regions (`region_occurs`). Diagram: `lanes/main/agents-2026-12-23/class-map/NOTE.md` | |
| Under which operations are the classes closed? | `OpsCountClosed`: `class_closed`, the table of the seven classes against calls by rules 2, 3, 4, first rows, completion, isolated sums and their parts. `OpsCountFive`: all are closed under rule 5 (`trans_in`, table `class_closed5`), so reading down to the first limit tape stays in the class (`first_limit`); open is only rule 4 for `OrdK` and `OrdC`. A call can lead from `OrdW` out of `OrdA` (`call_out`); the largest part closed under all calls (`safe_iff`). Table: `lanes/main/agents-2026-12-23/rule-five/NOTE.md`, proofs of the other rows: `lanes/main/agents-2026-12-23/class-closure/NOTE.md` | |
| What lies in `JointInput WideZ` but not in `OrdZ`? | `LeafOut`, `LeafIn`, `LeafRest` | |

The decisions are searches that halt; there is no bound for their running time.

## Names at other bases

A base `T` is supported if `Jumps T F` holds for some function `F`. The programs take a budget. They are right whenever they answer, and on their class the
answer is the same at all large budgets; no such budget is computed.

| Question | Module | In Main |
|---|---|---|
| Names for assembled blocks, sums and ω-pointers | `BasesBlock`, `BasesName` (`nameB`) | `nameB_right`, `nameB_answers` |
| Also blocks `U ++ S (slot U)` with a new step `S` | `BasesNext`, `BasesStep`, `BasesExt` (`nameN`) | `nameN_right`, `nameN_answers` |
| Also products and powers of named blocks | `BasesTimes` (`nameP`) | `nameP_right`, `nameP_answers`, `nameP_compared` |
| A name of ω^x from a name of x | `BasesPower` (`expR`); tables of epsilon numbers in `BasesTable` | `omega_power_named` |
| Does every composite input have a name at every supported base? | `BasesShift` (existence) | `composite_has_name` |
| Runs in the kernel | `BasesRun`, `BasesZeta`, `BasesPowerRun` | |

## Names that changed on 23 December 2026

Two modules declared the same name in several cases, so they could not be imported together. Only names changed, no statement or proof.

| Old | New | Declared in |
|---|---|---|
| `Ends` | `EndTape` | `PureTape` (`Ends` in `LeafAsk` is unchanged) |
| `St`, `Single` | `OpenRow`, `OneOpen` | `PureRows` |
| `node_mem` | `node_has` | `PureHole` |
| `inc_san` | `inc_san_all` | `PureWord` |
| `Same` | `SameAll` | `PureTree` |
| `Kept` | `CoreOr` | `PureRed` |
| `Ext` | `AnsExt` | `LeafAsk` |
| `lowT` | `lowTm` | `LeafJoin` |
| `Tri` | `Ans3` | `LeafCls` |
| `LowR` | `ScrLow` | `UniqMix` (`LowR` in `WqoMark` is unchanged) |
| `cmpR`, `cmpR_eq` | `cmpFast`, `cmpFast_eq` | `FastUse` (`cmpR` in `LeafJoin` is unchanged) |
| `rowE`, and `rowE_…` in the names of theorems | `rowOrd`, `rowOrd_…` | `SameRank`, `SameLex`, `SameTwo`, `SameShort` (`rowE` in `WqoEv` is unchanged) |

Older notes, and the copies of the sources in the `scratch` folders, still use the old names.
