# The modules of CROSS-ROOT: what each one proves, and what rests on it

Made by a program (`lanes/main/agents-2026-12-23/library-map/scratch/make.sh`) from the compiled files at commit b936995, 23 December 15:30; the lines in words and the guesses in section 3 are written by hand. 825 modules `LogicUnity.CrossRepo.RoadCrossRoot…`, 233763 lines, 15890 theorems. The prefix `RoadCrossRoot` is left out below. The other modules `Road*.lean`, those of the other tracks and the later ones, have one line each in section 5, made by another program.

New here? Read [START-HERE.md](START-HERE.md) and [EXPOSITION.md](EXPOSITION.md) first; they explain the words tape, row, call, rank, chain, and the classes. Then section 2.1 below.

## 1. How to read the table

Each line gives the module, what it proves, one of its theorems, and in brackets the main results that rest on it. "Rests on" is read from the proofs, theorem by theorem: some definition or theorem of the module occurs, directly or through others, in the proof or the statement of the main result.

| Letter | Main result | Rests on so many modules |
|---|---|---|
| M | `mainResults` | 322 |
| W | `moreResults` | 399 |
| A | `arithResults` | 355 |
| P | `rootResults` | 33 |
| L | `runResults` | 249 |
| J | `jointResults` | 326 |
| N | `countResults` | 282 |
| B | `baseResults` | 222 |
| F | `benchmark`, the completion test | 14 |
| Q | `mainQuestion_iff` | 9 |
| R | a theorem named in the row CROSS-ROOT of ROADMAP.md or in STATE.md (27 theorems) | 334 |
| 2b | stage 2b | 14 |
| 2c | stage 2c (30 theorems) | 319 |
| 3 | stage 3 (69 theorems) | 96 |
| K | Track A (7 theorems) | 9 |
| T | the gap theorem `TreeGap.gap_theorem` | 1 |
| C | none of these, but a theorem of the collections (section 2.2) | 57 |
| – | neither | 142 |

Limits. A tactic, a notation or a rewriting step that holds by definition leaves no trace in a proof: so `MainCompTac`, the tactic behind the results on computability, shows too little. ROADMAP.md names more modules than theorems; a module that is only named there has no letter for it. A theorem that the compiler generated twice is counted in one of the two modules. The letters say what is used, not what is worth reading.

The theorems meant by the letters with several: **R** `fit_iff`, `names_named`, `names_ordK`, `ordK_test`, `ordC_test`, `ordW_test`, `ordA_test`, `compare_ranks`, `ordK_ranks`, `ordC_ranks`, `ordA_ranks`, `sevenT_spec`, `call_out`, `farQ_spec`, `sound_compare`, `attained_iff`, `class_ranks`, `enough_iff`, `plainRank_iff`, `canon_all`, `run_hardy`, `canonS_shortest`, `eps_joint`, `class_least`, `shorter_both`, `joint_gap_both`, `joint_gap`; **2c** `tame_compare`, `tameB_spec`, `tameP_pr`, `Tried.exact`, `stable_needed`, `five_iff`, `fit_iff`, `ncmp_sound`, `names_named`, `names_ordK`, `covP_wqo`, `covW_wqo`, `names_wqo`, `lift_wqo_all`, `lift_rank_V`, `rowsC_least`, `Counter.no_least`, `rank_no_least`, `four_no_answer`, `least_five_measure`, `least_five_rank`, `covL_joins`, `nest_rank`, `nest_wqo`, `nest_antichain`, `names_antichain`, `lift_rank`, `liftC_ord`, `gap_thm`, `gap_rows`; **3** `same_iff`, `below_iff`, `rankIso`, `card_pred_le`, `mitchell_iff_mem`, `absolute_of_few`, `Measured.compare`, `size_needed`, `Short.initial_part`, `Short.iterate_sets`, `inner_initial`, `normalAt_iff`, `iter_ample`, `iter_sets`, `set_iterate`, `iterate_small`, `iterate_delta`, `set_initial`, `set_iterate_of_countable`, `siter_isIter`, `iter_unique`, `iterated_ultrapower`, `iterated_compare`, `exists_level_card`, `NormalFilter.answers`, `exists_level_ideal`, `measure_iff_atom`, `measure_of_dense`, `named_iff_free`, `nlt_iff`, `nlt_primrec`, `all_named`, `cmp_iff`, `cmp_primrec`, `recover_iter`, `recover_plus`, `each_needed`, `occurs_iff`, `least_copy`, `agree`, `same_infinite`, `occursFin_iff`, `three_no_least`, `least_full`, `least_without_sums`, `minCopies_iff`, `minCopies_iff`, `answers_iff_measure`, `no_absolute_of_rank`, `one_mover`, `minCopies_primrec`, `minCopies_primrec`, `not_along_nat`, `stageAgreed_of_limit`, `agrees_omega_without_smallness`, `compare`, `Measured.wellFounded`, `order_compare`, `no_total_measure`, `smaller_domain`, `Long.initial_part`, `ladder_not_long`, `next_level`, `same_sets`, `inner_iff`, `inner_sets`, `finite_not_enough`, `no_least_copy`, `minCopies_below`; **K** `four_common`, `laws_iff`, `ordLaws_iff`, `hasForm_iff`, `four_whole_iff`, `four_same_iff`, `core_no_laws`.

## 2. The modules by subject

From 2.3 on the sections stand so that a later one rests on earlier ones: 89 of 100 citations between them go backwards. "Cites most" lists the sections with at least a tenth of the citations; sections 2.1 and 2.2 cite everything.

### 2.1 The statements for a first reader

Tapes, rules, ranks, classes and results written out again with mathlib and plain definitions only (namespace `Plain`), and the proofs that they agree with the library. Start here.

- **`PlainMain`** Statements only: the main question and the first main results, defined over mathlib alone. [M W A L J N Q]
- **`PlainMainProof`** These statements hold, and the main question asked there is the one of the library. `mainQuestion_iff`, `mainResults` [M W A P L J N B Q]
- **`PlainMore`** Statements only: further results (shortest tapes, canonical tapes, coverings, tapes outside `OrdA`, the tree theorem). [W A L J N B]
- **`PlainMoreProof`** These further statements hold. `moreResults` [W]
- **`PlainArith`** Statements only: computing with names (decision, order, sum, product, power, the sequences x[n]). [A L N]
- **`PlainArithProof`** These statements about computing with names hold. `arithResults` [A]
- **`Plain`** The rules and the rank of section 1 of the exposition, line by line. [M W A P L J N B Q R]
- **`PlainRank`** The rank as worded in the exposition is the rank of the library. `plainRank_iff` [M W A P L J N B Q R]
- **`PlainOps`** The two operations of section 1, isolated sum and ω-pointer, as worded, with their ranks. `pointer_rank` [M W A P J B]
- **`PlainNames`** The chain and the names as worded. `reached_iff` [M W A P L J N B Q]
- **`PlainMainBase`** The constant C, the functions Fₙ[p,q] and the values of expressions are those of the library. `limit_iff` [M W A J N B]
- **`PlainMainTrees`** Definitions only: trees and words of the recursive class, and the wider trees of `OrdW`. [M W A J N B]
- **`PlainMainTreesFrom`** From these trees to those of the library; the blocks of both are the same. `recBlock_eq` [M W A J B]
- **`PlainMainTreesTo`** From the trees of the library to these: rows, amounts, ranks. `last_W` [M W A J B]
- **`PlainMainTreesProof`** The blocks of the recursive class as defined there are those of the library. `tow_eq` [M W A J B]
- **`PlainMainWideProof`** The wider blocks as defined there are those of the library. `wide_rank` [M W A J]
- **`PlainMoreClass`** Canonical and shortest tapes of the recursive class are computable functions; agreement of the plain statements. `canonF_computable` [W A L J B]
- **`PlainMoreCover`** The covering relation, and tapes with a rank outside `OrdA`, for the plain statements. `covered_iff` [W A]
- **`PlainMoreLeast`** Tapes with the least number of rows among those reached from the chain, for the plain statements. `beginning_iff` [W A L J N]
- **`PlainMoreRows`** The tree theorem and the order read from the rows, for the plain statements. `goal_tape` [W A L N]
- **`PlainArithNames`** Names: decision, comparison, canonical names, arithmetic, as computable functions. `total_search` [A L J N]
- **`PlainArithTerm`** Product and power on terms as computable functions. `mulT_spec` [A J]
- **`PlainArithSeq`** The sequence x[n] of a name: one entry for each n, supremum, Bachmann's property, Hardy functions. `entry_iff` [A L N]
- **`PlainArithCover`** Operations on tapes, the covering, and the ranks of the recursive class, for the statements on names. `tapesClosed` [A]
- **`PlainRoot`** Statements only: tapes with one root, addresses, and two comparisons of them. [P]
- **`PlainRootProof`** These statements hold. `rootResults` [P]
- **`PlainRootBase`** Addresses and the comparison by rows: agreement with the library; when it is right, and roots where it is wrong. `denotes_iff` [P]
- **`PlainRootSecond`** The second comparison: agreement with the library; it is computable and never wrong. `careful_eq` [P]
- **`PlainRun`** Statements only: how long a tape runs, and the Hardy and fast-growing functions. [L N]
- **`PlainRunProof`** These statements hold. `runResults` [L N]
- **`PlainRunJoint`** Statements only: the joint class as a whole; which sums, products and powers stay in it. [J]
- **`PlainRunJointProof`** These statements hold. `jointResults` [J]
- **`PlainRunNames`** Statements only: the parts of an ordinal, the natural sum, numbers of names, several tapes with one counter. [J N]
- **`PlainRunNamesProof`** These statements hold. `countResults` [N]
- **`PlainRunParts`** Parts, natural sum and multiplication from the left: agreement with the library, and the programs. `parts_iff` [J N]
- **`PlainBase`** Statements only: names over other bases than the epsilon step. [B]
- **`PlainBaseProof`** These statements hold. `baseResults` [B]
- **`PlainBlocks`** Assembled blocks and the joint class as worded in the exposition. `joint_right` [M W A P J N B]
- **`PlainClasses`** The classes `OrdP`, `OrdK`, `OrdC` as worded in the exposition. `class_order` [M W A P L J N]
- **`PlainRead`** Two kinds of leaves (written blocks and blocks of terms) by rules on rows. `written_iff` [M W A J N B]
- **`PlainWritten`** The rank of a written block by rules. `adds_iff` [M W A J N B]
- **`PlainLeaves`** The leaves and small blocks of the exposition are assembled blocks. `leaf_iff` [M W A J B]
- **`PlainTrees`** For each constructor of trees and words: its rows, amount and rank. `class_answer` [M W A J N B]
- **`PlainLevels`** The functions G[p,q] and Fₙ as worded, and the ranks of the chain. `T_first` [–]
- **`PlainAnswers`** What the programs answer on `OrdP`, `OrdK` and `OrdC`, in the words of the exposition. `classC_compare` [M W R]

### 2.2 Collections: the main theorems restated in one place

These files end the lines of the library. Most of them restate theorems with all hypotheses; the last six add facts that audits asked for. What only they use has the letter C.

- **`Main`** The main theorems with all hypotheses, in one import, and the words explained. [–]
- **`MainClass`** The main theorems on the recursive class. `constructors_needed` [C]
- **`MainJoint`** The main theorems on the joint classes. `power_rank` [J]
- **`MainNames`** The main theorems on names at supported bases. `composite_has_name` [C]
- **`MainMore`** The main theorems on the larger classes, names as ordinals, runs, and numbers of rows. `lower_one` [C]
- **`MainOrder`** The main theorems on orders of tapes, closure of the classes, one common root, and the known cases of the main question. `membership_test` [C]
- **`MainOpen`** The open points as exact statements: which implies which, and which cases are known; none is decided here. `run_partrec` [M W A L J N Q R 2c]
- **`WqoOpen`** Open points on the sequences at epsilon numbers, as exact statements. `fs_zeta` [C]
- **`MainStage`** One import for the stage files. [–]
- **`MainStage0`** Stage 0, pure R₂: the theorem behind each entry of the roadmap. `consistency_locally` [C]
- **`MainStageThree`** Stage 0+, order three below (b+1)·ω^ω: the theorem behind each entry. `mixed_embedding_iff` [C]
- **`MainStage2b`** Stage 2b, Mixed tapes: the theorem behind each entry. `stem_chart` [C]
- **`MainStage2c`** Stage 2c, all valid tapes: the theorem behind each entry. `composite_compare` [C]
- **`MainStageMeasure`** Stage 3, one measure and coiteration: the theorem behind each entry. `rank_finite` [C]
- **`MainStageRank`** Stage 5, elementary maps of a limit rank: the theorem behind each entry. `support_and_range` [C]
- **`MainStageAlgebra`** Track A and maps between models: the theorem behind each entry. `fragments_test` [C]
- **`MainStageNotes`** Four older notes at the points where they stopped. `doubletree_same_class` [C]
- **`OpsFacts`** Facts that an audit found without a theorem, among them: the ranks of `OrdP` are a least set. `rankP_is_least` [C]
- **`PlainWit`** The hypotheses of the statements on new ranks can hold. `above_seed` [C]
- **`PlainWitLimit`** The classes of the limit programs have members. `closingG_ex` [C]
- **`PlainWitRun`** Two tapes of rank ω whose runs differ. `run_two_seqs` [C]
- **`PlainWitSlow`** At rank ω the bound on the rows of a call is not always attained. `rows_omega_strict` [C]
- **`PlainWitOld`** Two rows of the roadmap in the exact form that the older theorems give. `stem_of_chart` [C]

### 2.3 Names in the chain and their arithmetic (first round)

A name is a walk from a root of the chain. These modules give the first programs: comparison, sums, products, powers, epsilon numbers. Cites most: 2.4.

- **`Literal`** A tape alone is translated into the chain where it stands there literally. `prefix_named` [M W A P L J N B Q R 2c]
- **`Embedding`** The codes embed into the names, in order and cofinally, also at each exact first root. `qiCodeName_order` [C]
- **`Endpoint`** Every endpoint reached in the chain has a name, the roots included. `endpoint_iff` [M W A L J N B R 2c]
- **`Total`** At the epsilon base: a total function that gives a name exactly for the recognized Mixed tapes. `qiName_iff` [M W A L J N B R 2c]
- **`Addition`** Addition on the full chain of names at any supported base. `qiAdd_spec` [M W A L J N B R 2c]
- **`Amounts`** Combining histories under sums of principal terms. `Written.more` [M W A L J N B R 2c]
- **`SumBody`** A list of principal terms is read as one literal sum. `lift_reach` [M W A L J N B R 2c]
- **`SumNormal`** The literal sum tape is reached, with decompositions that can be checked. `unpackTerms_encode` [M W A L J N B R 2c]
- **`AddDigits`** The digits of a name are found and added by a program. `joinTerms_hits` [M W A L J N B R 2c]
- **`Remainder`** Subtracting a feedback step from a list of principal terms. `Amount.debit_step` [M W A L J N B R 2c]
- **`TimesOmega`** Multiplication on the right by omega for all accepted names. `qiTimesOmega_spec` [M W A L J N B R 2c]
- **`Multiply`** Ordinal multiplication on chain names in the power interval. `checked_value` [M W A L J N B R 2c]
- **`MultiplyPieces`** Product with a single principal term. `mulTerm_hits` [M W A L J N B R 2c]
- **`Cantor`** Ordinary Cantor normal forms below ε₀ in every root of the chain. `pureName_spec` [M W A L J N B R 2c]
- **`CantorCut`** The names below ε₀ are recognized, and their notation is computed. `toNote_iff` [M W A L J N B R 2c]
- **`Log`** Moves are recorded that use an earlier entry at a higher stage, position or coefficient. `Logged.origin` [M W A L J N B R 2c]
- **`LogGraph`** The leading exponent of a name is found. `exp_log_cancel` [M W A L J N B R 2c]
- **`PowerCheck`** Multiplication by a positive power of ω is verified. `confirmPower_hits` [M W A L J N B R 2c]
- **`PowerCuts`** Closing all smaller exponents under products, layers and the stub. `Library.diag` [M W A L J N B R 2c]
- **`PowerGraph`** The graph of x ↦ ω^x is searched in both directions. `powerTrial_hits` [M W A L J N B R 2c]
- **`PowerInduction`** What is needed below an exponent to name its power. `Library.below` [M W A L J N B R 2c]
- **`PowerLimit`** A literal boundary for the interval where powers are named. `powerLimit_mul` [M W A L J N B R 2c]
- **`PowerRange`** All powers below ε_(ω^ω) have names. `standard_power` [M W A L J N B R 2c]
- **`PowerRules`** Rules for blocks together with names of their exponents. `buildLog_ok` [M W A L J N B R 2c]
- **`PowerStep`** From one epsilon number to the next: labels for all exponents between. `PowerRange.step` [M W A L J N B R 2c]
- **`PowerWitness`** Certificates for logarithms from smaller ones. `Explained.power` [M W A L J N B R 2c]
- **`SmallCode`** A computable language of small blocks: rows and a notation for the exponent. `Present.join` [M W A L J N B R 2c]
- **`SmallCone`** Every exponent below ε₀ has a small code in place. `small_available` [M W A L J N B R 2c]
- **`SmallPower`** Exponentiation and iteration preserve completeness of the codes. `FullCode.diag` [M W A L J N B R 2c]
- **`SmallProduct`** Complete families of coded lower powers. `FullCode.mul` [M W A L J N B R 2c]
- **`Choose`** A program finds a certified small block of a given exponent. `pick_unique` [M W A L J N B R 2c]
- **`Extend`** A stub supports all smaller right factors. `Fits.count` [M W A L J N B R 2c]
- **`Initial`** Every smaller power of ω occurs with its initial row in place. `carries_eps` [M W A L J N B R 2c]
- **`InitialOrder`** Blocks below a common block are compared with the initial row kept. `initial_unique` [M W A L J N B R 2c]
- **`BlockIndex`** Epsilon numbers indexed by named blocks. `joinBlocks_ok` [M W A L J N B R 2c]
- **`BlockLeaves`** Two tests that name a literal block from its rows. `pathBlock_hits` [M W A L J N B R 2c]
- **`BlockOps`** Products, powers and next epsilon numbers of named blocks. `ValueBlock.next` [M W A L J N B R 2c]
- **`EpsilonGraph`** Between an epsilon index and its fixed point in the same chain. `indexTrial_hits` [M W A L J N B R 2c]
- **`EpsilonInverse`** Exact tests for epsilon indices and their images. `qiEpsilon_spec` [M W A L J N B R 2c]
- **`EpsilonLetters`** A computable supply of small letters and epsilon letters. `epsilon_explained` [M W A L J N B R 2c]
- **`EpsilonPath`** The epsilon step can be repeated inside the fixed beginning. `fixedPair_covers` [M W A L J N B R 2c]
- **`NextEpsilon`** The next epsilon number as a program. `nextTrial_hits` [M W A L J N B R 2c]
- **`Arithmetic`** Total programs for arithmetic, with exact tests of their domains. `mulName_spec` [M W A L J N B R 2c]
- **`ArithmeticQi`** The same programs at the epsilon base, without parameters. `qi_arithmetic` [M W A L J N B R 2c]
- **`Test`** Two walks are compared as ordinals. `less_no` [M W A L J N B R 2c]
- **`Relocate`** Which roots can carry a given name is decided. `relocate_spec` [C]
- **`LeastName`** The least name of an ordinal is computed. `qiNormalize_eq` [C]
- **`Digits`** The digits of an ordinal as a list of literal blocks. `placed_inplace` [M W A L J N B R 2c]
- **`DigitsOf`** The digits of a named ordinal by one descent. `DGood.copy` [M W A L J N B R 2c]
- **`DigitsHalt`** This descent ends, and gives the right digits. `below_root` [M W A L J N B R 2c]
- **`DigitsSum`** Sums, products with ω and undoing a call, computed from digits. `timesOmegaR_settles` [M W A L J N B R 2c]
- **`DigitsRun`** Digits, sums and products of names, evaluated by the kernel. `three_digits` [–]
- **`Guards`** Tests on rows for the hypotheses of sums and ω-pointers. `omega_valid` [M W A P L J N B R 2c]
- **`RawRules`** Rules that translate raw tapes, each with a finite check. `Translated.back` [M W A L J N B R 2c]
- **`Recipe`** Finite certificates for a translation beyond Mixed tapes. `Covered.back` [M W A L J N R 2c]
- **`RecipeSearch`** A search for such certificates from the tape alone. `transPlus_cmp` [M W A L J N B R 2c]
- **`TreeSearch`** All finite derivations are listed. `Machine.fromTape_iff` [M W A L J N B R 2c]
- **`Trial`** Bounded computations: a positive answer stays. `trial_value` [M W A L J N B R 2c]

### 2.4 Mixed tapes: from a tape to a name

The older class of Codex. The compiler reads the expression of a Mixed tape and writes its place in the chain. Cites most: 2.3, 2.5.

- **`AllMixed`** Every recognized Mixed tape is translated to a name at a root given by the tape. `transMixed_cmp` [M W A L J N B R 2c]
- **`Mixed`** Where Mixed tapes stand literally in the chain, and where this stops. `mixed_sound` [M W A L J N B R 2c]
- **`Named`** Names for all Mixed ranks: existence, and exact change of index in one band. `seed_indices` [M W A L J N B R 2c]
- **`Plan`** Which expressions the compiler accepts is decided. `plan_total` [–]
- **`Clean`** Accepted expressions are already canonical. `source_total` [M W A L J N B R 2c]
- **`Compile`** The compiler for position-led expressions. `pad_fits` [–]
- **`CompileRank`** The compiler is right. `compile_rank` [–]
- **`Locate`** A translator from the tape alone, with a decidable domain. `transIndex_domain` [–]
- **`LeastRoot`** The highest stage of an expression is exactly its first possible root. `transMixed_first` [C]
- **`Canonical`** The least root and least path for every Mixed rank. `canonicalName_spec` [C]
- **`PositionLed`** Moves in all positions, with every legal word of pointers. `seeded_total` [–]
- **`Band`** What the recursion keeps for a position or a coefficient. `band_move` [–]
- **`Barrier`** Smaller operations below a threshold are closed. `Barrier.lower` [M W A L J N B R 2c]
- **`Emit`** A list of digits is written below one index block. `Fits.place` [M W A L J N B R 2c]
- **`Feedback`** The compiler is total up to the next fixed point. `spend_fixed` [M W A L J N B R 2c]
- **`History`** The largest earlier higher head bounds position, coefficient and index. `History.bounds` [M W A L J N B R 2c]
- **`Indices`** Any finite word of indices in one interval. `mixed_indices` [–]
- **`Loop`** An index is used up in any number of feedback steps. `spend_bound` [M W A L J N B R 2c]
- **`Open`** Opening axis, reader and feedback repetitions from a spare instruction. `Spare.scan_to_feedback` [M W A L J N B R 2c]
- **`Origin`** One executable moving section, starting from any suitable earlier instruction. `from_axis` [M W A L J N B R 2c]
- **`Pass`** Iteration through the first value above a given block. `pass_bound` [M W A L J N B R 2c]
- **`Reader`** Iteration of a coefficient, with a tie at the last step. `run_scan` [M W A L J N B R 2c]
- **`Record`** A moving section with any inner stages is recorded. `record_hits` [M W A L J N B R 2c]
- **`Select`** Searching a finite list of translated moves for a starting block. `choose_spec` [M W A L J N B R 2c]
- **`Spare`** Preserving the next full instruction. `Spare.feed_emit` [M W A L J N B R 2c]
- **`Thresholds`** Three bounds sufficient for translation from an earlier block. `scan_pass` [M W A L J N B R 2c]
- **`Window`** The whole interval of indices over a reading base. `window_exists` [M W A L J N B R 2c]
- **`WindowSpend`** The free and exact starts of the index loop. `section_succ_eq` [M W A L J N B R 2c]
- **`Calc`** The cone law for position and coefficient blocks, and the first Mixed rank above C. `InPlace.under` [M W A L J N B R 2c]
- **`CalcChain`** In one cone the nodes are ordered by reaching each other. `cone_chain` [M W A L J N B R 2c]
- **`CalcClosed`** The class of sources built from the seed by moves is closed. `transSrc_cmp` [M W A L J N B R 2c]
- **`CalcCore`** A raise inside a move of grade one, and ranks over a free base. `indexed_free_base` [–]
- **`CalcCross`** A coefficient at a position of the same level. `coef_below` [M W A L J N B R 2c]
- **`CalcIndex`** Index blocks over a free base. `letterSrc_named` [M W A L J N B R 2c]
- **`CalcLed`** One translation for all position-led sources. `pb_reached` [M W A L J N B R 2c]
- **`CalcLevel`** The order inside one level, and absorption there. `transNF2_halts` [–]
- **`CalcNormal`** When a move collapses to its coefficient. `collapse` [M W A L J N B R 2c]
- **`CalcPosition`** Positions other than the seed. `image_initial` [M W A L J N B R 2c]
- **`CalcReading`** Towers over a general position (reading bases). `trans3_halts` [M W A L J N B R 2c]
- **`CalcTower`** Towers of coefficients over the position of the seed. `transTower_compare` [M W A L J N B R 2c]
- **`Walk`** Addresses as walks (root number and path). `nameChild_code` [M W A L J N B R 2c]
- **`WalkCut`** Walks with cuts, their order, and the navigator that finds a tape in a cone. `nameCut_plain` [M W A L J N B Q R 2c]
- **`WalkEnd`** Every tape of a cone is named by the navigator. `comparisonE` [M W A L J N B Q R 2c]
- **`WalkRun`** Names with cuts are built and evaluated. `walkOf_sound` [C]
- **`WalkSmall`** Small blocks in closed form, without a search. `pickQ_sound` [M W A L J N B R 2c]
- **`WalkLess`** Two blocks are compared without a search over codes. `nav_lt` [M W A L J N B R 2c]
- **`WalkCompile`** The Mixed compiler without searches over codes. `pickR_sound` [M W A L J N B R 2c]
- **`WalkTrans`** The Mixed translator on names with cuts. `transMixedC_sound` [M W A L J N B R 2c]
- **`WalkExec`** This translator evaluated by the kernel. `first_exec` [C]
- **`WalkNormal`** One name with cuts for each ordinal. `qiNormalizeC_unique` [C]
- **`WalkNormalRun`** This normal form evaluated by the kernel. `seed_at_one` [C]
- **`WalkHalt`** The navigator stops on every root, also if there is no name. `navD_decides` [–]
- **`WalkImage`** Which rows an image of a source can have. `image_rows` [M W A L J N B R 2c]
- **`WalkInverse`** The source is found from its image without a search. `kinds_image` [M W A L J N B R 2c]
- **`WalkName`** One entry point for the names of the first two rounds. `nameR_sound` [–]
- **`WalkNameRun`** This entry point evaluated by the kernel. `mixed_pair` [–]
- **`WalkNameQ`** The entry point with the parser and small blocks in closed form. `nameQ_sound` [–]
- **`WalkNameQRun`** This entry point evaluated by the kernel. `across_kinds` [–]
- **`WalkLimit`** A limit clause that runs: closing rows over a base with the same head. `sameGR_law` [M W A L J N R 2c]
- **`WalkLimitRun`** This limit clause evaluated by the kernel. `missed_exec` [–]
- **`WalkAll`** The general limit clause with one function, runnable. `allWR_law` [–]
- **`WalkAllRun`** This general clause evaluated by the kernel. `all_raise_exec` [–]
- **`WalkParse`** The general clause with a parser of the word in place of a search. `allWP_law` [–]
- **`WalkParseComplete`** This parser finds every word. `parse_complete` [M W A L J N B R 2c]
- **`WalkParseRun`** The clause with the parser evaluated by the kernel. `p_cap2` [–]

### 2.5 Tapes under the limit rule: closing rows

A row that closes a word of steps gives a limit. These modules find its rank and its name. Cites most: 2.3, 2.4, 2.6.

- **`Limit`** Limit tapes that close an inscribed step, over any base. `advances_close` [C]
- **`LimitClose`** The rule for closing rows as a program. `base_close` [M W A L J N B R 2c]
- **`LimitExpr`** Words of steps as expressions, and one theorem for their ranks. `SegE.spec` [M W A L J N B R 2c]
- **`LimitForm`** The form of a limit tape: which last rows occur. `limit_last` [–]
- **`LimitIter`** All valid limit tapes are classified by their last row. `valid_limit_row` [M W A L J N B R 2c]
- **`LimitInner`** Closing over m copies of a step, and pointers into a step. `limitLaw_of_rest4` [M W A L J N B R 2c]
- **`LimitLetter`** Words in one step reduce to one letter. `inc_bounds` [M W A L J N B R 2c]
- **`LimitMember`** Closings over the reading bases of the chain are composite inputs. `index_twin_composite` [C]
- **`LimitMissed`** A valid limit tape with a rank below the height that the first clauses miss. `transFirst_missed` [M W A L J N R 2c]
- **`LimitShapes`** Further forms of limit tapes and their ranks. `acts_close` [M W A L J N B R 2c]
- **`LimitTwin`** One representative for each class of bases, and the combined program. `jump_close` [M W A L J N B R 2c]
- **`MinimalLimit`** What the first tape without an answer would look like. `MissingLimit.lower_iff` [–]
- **`CutCriterion`** An exact arithmetical test for an answer at such a tape. `MissingLimit.unique_graph` [–]
- **`BlindLimit`** No rule that sees finitely many entries finds the supremum of any sequence. `first_small` [–]
- **`BlindObstruction`** The same for increasing streams of names. `no_blind_limit` [–]
- **`LocalLimit`** An interface for a limit clause that sees finitely much. `Target.rewind_hits` [M W A L J N R 2c]
- **`LocalSound`** Every finite approximation through this interface is right. `localRun_progress` [–]
- **`LocalComplete`** With a right limit law this evaluator ends with an answer on every target. `localRun_spec` [–]
- **`LocalEquivalence`** A translator and a local limit rule can be made from each other. `local_equivalence` [–]
- **`Inc`** How a step increases an index, as an operation on names, and words with membership. `omegaLetter_copies` [M W A L J N B R 2c]
- **`IncAll`** Closings over words with one function, on every Mixed base. `idx_spec` [M W A L J N B R 2c]
- **`IncEps`** Words in the epsilon step and the interior pointer as clauses. `record_spare` [M W A L J N B R 2c]
- **`IncFixed`** Closings over a base whose head is above the step. `offset_absorb` [M W A L J N B R 2c]
- **`IncIdx`** The index of an ordinal relative to a section. `diag_pos_lt` [M W A L J N B R 2c]
- **`IncIndex`** The clause for index steps, with membership. `class_key` [C]
- **`IncInner`** A pointer at the closing row of a closed step. `capN_len` [M W A L J N B R 2c]
- **`IncJunk`** Two valid limit tapes of rank zero that are not composite inputs. `junk_case` [M W A L J N B R 2c]
- **`IncOmega`** The calls and the rank of every valid ω-pointer tape, with or without deletions. `omega_children` [M W A L J N R 2c]
- **`IncReader`** Closings over the self-position bases are endpoints of the chain. `reader_chain` [–]
- **`IncSame`** Closings over a Mixed base with the same head. `cnfVal_snoc` [M W A L J N B R 2c]
- **`IncSplit`** Every valid ranked limit tape reaches a deletion, or has none and begins with the stem. `nodel_limit_split` [–]
- **`IncStem`** A valid ranked tape that does not begin with the stem reaches a deletion. `third_row` [–]
- **`IncStep`** Steps over the bases of the chain. `upgrade_move` [M W A L J N R 2c]
- **`IncSum`** The compiler with digits below the seed. `History.small` [M W A L J N R 2c]
- **`IncWord`** Words with index letters over a base with the same head. `mem_addOnto` [M W A L J N B R 2c]

### 2.6 Composite inputs, and the general recursion over a clause

Tapes built from named blocks by isolated sums, ω-pointers and calls backwards. Cites most: 2.3, 2.4.

- **`Assembly`** Finite assemblies of blocks have one verified translator. `blocks_sound` [M W A L J N B R 2c]
- **`AssemblyDomain`** The domain of this translator as a closure on raw tapes. `composite_inv` [C]
- **`AssemblyRules`** The class is closed under arithmetic and calls backwards. `composite_ok` [C]
- **`AssemblySeeds`** One common input language for the raw translator. `rawStart_assembled` [C]
- **`Composite`** One translator from the tape alone for the class `CompositeInput`. `CompositeInput.ranked` [C]
- **`CompositeCanonical`** Canonical outputs of all these translations. `transFirst_Mixed` [C]
- **`ComposeRTerm`** Terms below ε_(ω^ω) and their arithmetic. `mulPow_spec` [M W A L J N B R 2c]
- **`ComposeRTape`** The literal block of a term. `pTape_block` [M W A L J N B R 2c]
- **`ComposeRPlace`** This block stands in place under the first root. `pTape_place` [M W A L J N B R 2c]
- **`ComposeRIndex`** Indices, notations and values of all ordinals below ε_(ω^ω). `term_exists` [M W A L J N B R 2c]
- **`ComposeRRead`** Names from terms, and the exponent of a literal block. `expo_reads` [M W A L J N B R 2c]
- **`ComposeRName`** A composite translator that recurses on the tape; it stops and is right. `nameC_halts` [M W A L J N B R 2c]
- **`ComposeRComplete`** It reads every assembled block. `builds_ex` [M W A L J N B R 2c]
- **`ComposeRCompare`** Raw composite tapes are compared inside the kernel. `sum_between` [–]
- **`ComposeREntry`** One entry point for composite inputs and the one-function limit clause. `nameR_cmp` [–]
- **`ComposeRRun`** The composite translator evaluated by the kernel. `lit_eq` [–]
- **`JointProgram`** The same recursion with any limit clause put in. `Done.block` [M W A L J N R 2c]
- **`JointRest`** The closure of a clause: there the translator stops; and which tapes remain. `nameJ_halts` [M W A L J N R 2c]
- **`JointParts`** The parts of a ranked tape, and recursion on them. `sum_parts` [M W A L J N R 2c]
- **`JointWide`** The case of the one-function clause, and a tape that needs it below the top. `closure_larger` [–]

### 2.7 Other bases than the epsilon step

The same translator at every supported base, with products and powers on names. Cites most: 2.3, 2.4, 2.6.

- **`BasesArith`** Products and powers of terms. `opowT_spec` [M W A J N R 2c]
- **`BasesTerm`** Terms over any increasing family of epsilon numbers, and their blocks. `pTape_place` [M W A J N R 2c]
- **`BasesBlock`** Assembled blocks over any list of supported bases. `Blk.ex` [M W A J B]
- **`BasesName`** The composite translator at every supported base stops and is right. `CompositeAt.ranked` [M W B R 2c]
- **`BasesNext`** The next value of an enumeration as an operation on names. `nextOf_window` [M W B R 2c]
- **`BasesShift`** Change between supported bases; the height stays the same. `deriv_beyond` [M W A L J N B R 2c]
- **`BasesPower`** Ω^x, x·y and x^y as programs on names, exactly on a closure of a table. `expR_iff` [M W R 2c]
- **`BasesTable`** Tables of epsilon numbers, and what their closure contains. `expR_eps` [M W R 2c]
- **`BasesStep`** Blocks with one more step over the assembled blocks. `BlkN.hit` [N B]
- **`BasesExt`** The composite translator with this block rule. `products_named` [B]
- **`BasesTimes`** The translator with products and powers of any two named blocks. `cl_next` [C]
- **`BasesZeta`** The least fixed point of ε has a concrete name. `zeta_order` [N B]
- **`BasesRun`** The translator evaluated at the derived base. `dRoot_rank` [B]
- **`BasesPowerRun`** Products and powers evaluated at the derived base. `zetaMul_order` [–]

### 2.8 Comparison of two addresses from any root

Here the root is any valid tape with a rank. The comparison by rows can be wrong if a tape on the way is not stable. Cites most: 2.3, 2.16.

- **`BasesUnst`** A valid ranked root with six rows at which the comparison by rows is wrong. `stable_needed` [P R 2c]
- **`BasesUnstCone`** If only finitely many unstable tapes are reached, the comparison is right (`Tame`); a test for this. `tame_compare`, `tameB_spec` [P R 2c]
- **`BasesTame`** Canonical names at such roots, and a primitive recursive test. `tameP_pr`, `Tried.exact` [P R 2c]
- **`BasesTameCount`** The tapes below the root of the counterexample, all listed with their ranks. `below_rank` [–]
- **`BasesTameFive`** All ranked roots with at most five rows: the comparison is right except at two of them. `five_iff` [P 2c]
- **`BasesExact`** The exact condition for the comparison by rows at a root (`Fit`). `fit_iff` [P R 2c]
- **`BasesExactNew`** A second comparison that needs no stability: never wrong, but it may give no answer. `ncmp_sound` [P 2c]
- **`BasesExactFive`** How far the second comparison goes; at one of the two roots it gives no answer. `four_no_answer` [2c]
- **`WqoFit`** Finitely many unstable tapes are not necessary for the comparison to be right. `sound_compare` [P R 2c]
- **`WqoFive`** With a normal measure, five is the least number of rows of a root where the comparison fails. `least_five_measure` [P 2c]
- **`WqoFiveRank`** The same from a nontrivial elementary map of a rank into itself. `least_five_rank` [2c]

### 2.9 The recursive class: blocks written by trees

The central class. A tree has a base and words of steps, letters and closings; its block has a computed rank. Cites most: 2.3, 2.4, 2.5, 2.6.

- **`GenWord`** Open words, closed words and interior pointers have one law for the rank. `opRows_len` [M W A L J N B R 2c]
- **`GenSyn`** Closings whose step is itself built from closings. `Syn.reads` [M W A L J N B R 2c]
- **`GenDesc`** Epsilon numbers described by their index sums. `Desc.add_spec` [M W A L J N B R 2c]
- **`GenStage`** The index relative to a head of any stage. `idxS_spec` [M W A L J N B R 2c]
- **`GenName`** These descriptions are canonical, can be compared, and have names. `cmpG_spec` [M W A L J N B R 2c]
- **`GenRead`** A reader for the general closings, checked by building the rows again. `GenBase.found` [M W A L J N B R 2c]
- **`GenParse`** A complete reader for the general closings, by a bounded search. `readG_tree` [M W A L J N B R 2c]
- **`GenBudget`** A larger budget for the leaves keeps every reading. `firstOk_mono` [M W A L J N B R 2c]
- **`GenCut`** Blocks of rank ω^f, f < ε₀, without a search. `cutOf_spec` [M W A L J N B R 2c]
- **`GenFast`** The writer without the search for letters. `nameC_sound` [M W A L J N R 2c]
- **`GenOrd`** Comparison by terms, without names, on a recursive closure. `OrdIn.ranked` [M W J B R]
- **`GenGap`** The joint translator with Dot's reader for gap terms. `translator_restU` [–]
- **`GenJoint`** The joint translator with general closings and deletions. `translator_rest` [–]
- **`GenExact`** Which closings have a rank that can be described: necessary conditions. `parts_of_describable` [–]
- **`GenIff`** Exactly which closings have a described rank. `describable_iff` [–]
- **`SymDesc`** Descriptions of epsilon bases, closed under every closing rule. `idxD_ok` [M W A L J N B R 2c]
- **`SymFine`** Descriptions with small digits at every depth. `none_small` [M W A L J N B R 2c]
- **`SymName`** These descriptions are canonical, can be compared, and have names. `Desc.unique` [M W A L J N B R 2c]
- **`SymRead`** Descriptions are read from tapes with closings iterated to any depth. `symD_sound` [M W A L J N B R 2c]
- **`SymWrite`** The compiler on these descriptions, runnable. `writeF_spec` [M W A L J N B R 2c]
- **`SymCode`** Limit laws with path codes as clauses of the joint recursion. `denotesE_code` [M W A L J N R 2c]
- **`SymJoint`** The joint translator over iterated closings, and a tape that needs it. `allW_wide` [–]
- **`MixSyn`** Closings over words of different steps. `MW.spec` [M W A L J N B R 2c]
- **`MixLaw`** The rank of a word made of different steps. `top_pass` [M W A L J N B R 2c]
- **`MixRead`** An exact reader for such rows. `mwd_complete` [M W A L J N B R 2c]
- **`MixFast`** A fast reader for such rows. `mixF_sound` [M W A L J N B R 2c]
- **`MixAll`** Every closing over small steps has a name. `small_word` [M W A L J N B R 2c]
- **`MixJoint`** The joint translator with closings over mixed words. `mixD_iff` [–]
- **`MixEx`** A mixed row, checked by the kernel. `mixE_target` [–]
- **`TreeSyn`** **The class**: trees over the leaves, with mixed words at every depth; rows, description and rank. `Tr.reads` [M W A L J N B R 2c]
- **`TreeAll`** The class contains the earlier trees and every closing over described steps. `every_row` [M W A L J N B R 2c]
- **`TreeStep`** Rows with interior pointers as segments. `innStep_exact` [M W A L J N B R 2c]
- **`TreeMove`** How a word acts on ranks, for any parts and letters. `Moves.row` [M W A L J N B R 2c]
- **`TreeRead`** An exact reader for the class. `readT_tree` [M W A L J N B R 2c]
- **`TreeFast`** A fast reader for the class; its answers are checked. `treeF_tree` [M W A L J N B R 2c]
- **`TreeOrd`** Comparison by terms on the closure of the class. `OrdZ.ranked` [M W A L J N B R 2c]
- **`TreeJoint`** The joint translator with the class. `translator_restZ` [M W A L J N B R 2c]
- **`TreeEx`** Rows whose parts are mixed rows, checked by the kernel. `nestT_target` [R]
- **`PtrLaw`** The rank of a pointer to any cut of a closed word. `Moves.ptr` [M W A L J N B R 2c]
- **`PtrRead`** Such pointers are read. `PtrBase.found` [M W A J R]
- **`PtrEx`** An example of such a pointer. `ptrE_rank` [–]
- **`DeepEx`** Rows with interior pointers inside words belong to the class. `PtrBase.tree` [–]
- **`NestLaw`** The rank law of a pointer into a closed row that is nested in the last closed word. `OpS.star` [M W A L J N B R 2c]
- **`NestRank`** Its rank on blocks. `Moves.nest` [M W A L J N B R 2c]
- **`NestEx`** Every such pointer is in the class. `every_nest` [–]
- **`OverLaw`** The law of a letter after a whole word. `over_rank` [M W A L J N B R 2c]
- **`OverStep`** The same as an amount and on ranks. `Pass.over` [M W A L J N B R 2c]
- **`OverEx`** Every small letter over a word is in the class. `every_over` [–]
- **`HighRow`** A pointer into a closed word nested at any depth. `Moves.high` [M W A L J N B R 2c]
- **`HighLaw`** Actions of every finite type, the tool for this row. `Mv.comp` [M W A L J N B R 2c]
- **`HighRank`** Bounds for these actions. `high_value` [M W A L J N B R 2c]
- **`HighFlat`** The rows of this construction written out. `high_flat` [M W A L J N B R 2c]
- **`HighEx`** Such pointers at every depth are in the class. `every_high` [–]
- **`AnyFlat`** The rows of a word with a marked cut. `Moves.cut` [M W A L J N B R 2c]
- **`AnyLaw`** Words and closings after a cut, at every type. `cutP_mv` [M W A L J N B R 2c]
- **`AnyRank`** The value of a pointer to a cut, with anything after it. `any_value` [M W A L J N B R 2c]
- **`AnyEx`** Pointers to any cut are in the class; examples. `every_cut` [–]
- **`RepLaw`** Several rows to one cut. `Moves.rep` [M W A L J N B R 2c]
- **`RepEx`** Examples for several rows to one cut. `rep_lt` [M W A J R]
- **`SameLaw`** Words and rows between the rows to one cut. `Moves.same` [M W A L J N B R 2c]
- **`SameOrder`** The order of rows to cuts over one word. `mix_amount` [M W A J B R]
- **`SameNorm`** One constructor `mk` replaces the three constructors for pointers to a cut. `norm_plain` [M W A J R]
- **`SameExp`** The exponent of a sequence of rows is computed. `Moves.every_exp` [–]
- **`SameRank`** The rank of a tape with any list of rows after a described word. `rows_rank` [–]
- **`SameLex`** Lists of rows are ordered lexicographically by their counts. `rowOrd_lt_iff` [–]
- **`SameShort`** The shortest list of rows with a given rank. `rows_short` [–]
- **`SameTwo`** Two cuts of one word, each with a list of rows. `rowOrd_cuts` [–]
- **`SameBack`** A last row to an enclosing start. `Moves.back` [–]
- **`SameDrop`** When a word between two rows to one cut can be dropped. `drop_word` [C]
- **`SamePlan`** Any rows after a row to a cut. `Moves.plan` [–]
- **`SamePlain`** The class without the three older constructors; amounts stay. `plain_top` [–]
- **`SameEx`** Examples for words between rows to one cut. `same_eq` [–]
- **`PureRed`** Which constructors of words can be written by others. `red_ok` [M W A J R]
- **`PureMin`** Exactly which sets of constructors give the whole class. `enough_iff` [R]
- **`PureNot`** Three constructors cannot all be left out. `not_redundant` [M W A J R]
- **`PureHole`** The tree that shows this: its last row needs an inner closed word. `hole_word` [R]
- **`PureTape`** The last word of every tree with these rows. `tape_row` [R]
- **`PureIff`** Which trees can be written without the three constructors. `pure_iff_fit` [M W A J R 2c]
- **`PureTree`** Trees without the three constructors at any depth. `pure_tree` [R]
- **`PureTop`** Plain words with the same amount, steps bounded by the base. `low_top` [M W A J R]
- **`PureWord`** Plain words with the same amount over a base that bounds the parts. `amount_plain` [M W A J R]
- **`PureLow`** For this, an amount of the word is enough. `inc_mono` [M W A J R]
- **`PureNorm`** The rewriting for words that only have an amount. `san_ok` [M W A J R]
- **`PureRows`** What the rows of steps, words and leaves look like. `word_ref` [R]
- **`PureFam`** A family of rows for each number of the constructor `hi`. `fam_word` [C]
- **`PureAll`** The constructor `hi` is needed with every number. `hi_each` [–]
- **`PureEx`** The constructor `ptr` is redundant; an example. `amount_not_fine` [–]
- **`WriteTape`** A tape for every description. `described_iff` [M W A J N B R 2c]

### 2.10 Deciding the class and comparing without a budget

Readers with a search bound are replaced by programs that stop on every tape, then by fast ones. Cites most: 2.3, 2.4, 2.5, 2.6, 2.9.

- **`LeafNav`** Tapes of one cone are ordered, and how far the navigator has to go. `linear` [M W A L J N B R 2c]
- **`LeafDigits`** How far the search for digits has to go. `short_state` [M W A L J N B R 2c]
- **`LeafPath`** The budget a leaf with a given number of rows needs. `pathLeaf_enough` [M W A L J N B R 2c]
- **`LeafCount`** A bound for the number of valid tapes of a given length. `nodup_valid_length_le` [M W A L J N B R 2c]
- **`LeafTree`** The budget is computed from the tape, and membership in the class is decided. `treeD_budget` [M W A L J N B R 2c]
- **`LeafRun`** The exact reader without a budget, in a form that runs. `treeT_eq` [M W A L J N B R 2c]
- **`LeafAsk`** The closure is read without a budget; on valid ranked tapes the search ends. `askF_halts` [M W J B R]
- **`LeafHalt`** A comparison on the closure that stops, and its decision on ranked tapes. `readF_iff` [J]
- **`LeafCls`** The closure of any decidable clause for leaves is decidable on ranked tapes. `askB_cls` [M W A P J R 2c]
- **`LeafIn`** Which clauses of the joint class lie over trees. `pure_clear` [M W A L J N R 2c]
- **`LeafSame`** The class without a budget is the old class. `expo_assembled` [M W A J B R 2c]
- **`LeafOut`** Tapes of the joint class outside `OrdZ`. `OrdZ.lead` [M W A L J N R 2c]
- **`LeafJoin`** **`OrdK`**: one class with the chain cones; names, comparison, decision. `cmpK_spec` [M W A L J N R 2c]
- **`LeafNamed`** Names on the joint class without a budget. `nameL_spec` [–]
- **`LeafRest`** Two similar rows, one inside the class `OrdK` and one outside. `innT_out` [C]
- **`LeafChain`** How long the image along a chain of calls can get. `M_length_le` [L N]
- **`LeafLong`** Short tapes with very long chains of calls. `t3_chain` [–]
- **`LeafEx`** The computed budget on examples. `Tr.run` [–]
- **`FastTab`** Tables and programs with a memory. `Tab.look_add` [M W A J R]
- **`FastRun`** Values and costs of such programs. `run_rtM` [M W A J R]
- **`FastProg`** The reader of the class with a memory. `stepAt_def` [M W A L J N B R 2c]
- **`FastRead`** It reads every tape of a family of polynomial size once. `run_readM` [M W A J R]
- **`FastPure`** The reader with fewer candidates gives the same answers. `bodyV_eq` [M W A J R]
- **`FastStep`** Where a step of a word ends is read directly. `Wd.occ_stop` [M W A J R]
- **`FastWord`** The readers of words do not depend on their fuel. `wordT_fuel` [M W A J R]
- **`FastForm`** Equations for the readers of cuts. `AF_eq` [M W A J R]
- **`FastWd`** Costs of closings, atoms and words. `run_wordM` [M W A J R]
- **`FastCut`** Costs of the programs for words. `run_rt` [M W A J R]
- **`FastExpo`** The exponent of a block with a memory. `expoT_eq` [M W A J R]
- **`FastLeafs`** Readers of leaves without repeated work. `blockE_eq` [M W A L J N R 2c]
- **`FastAll`** The reader with a memory in every part, equal to the old one. `readD'_eq` [M W A J R]
- **`FastUse`** Comparison and canonical tapes over this reader. `pickR_eq` [–]
- **`FastShape`** A row in the cone of a chain root has one of seven shapes. `thru_up` [W A L N 2c]
- **`FastShift`** Copies keep the laws of the shapes. `copy_good` [W A L N 2c]
- **`FastTape`** Tapes with lawful shapes are closed under a step. `copy_step` [W A L N 2c]
- **`FastMove`** A step takes a lawful tape to a lawful tape. `step_lawful` [W A L N 2c]
- **`FastCone`** Every tape in the cone of a chain root is lawful. `famF_lawful` [W A L N 2c]
- **`FastWalk`** The navigator takes polynomially many steps. `navC_steps` [–]

### 2.11 Canonical and shortest tapes of the recursive class

One tape for each rank of the class, the least number of rows, and shorter tapes outside the class. Cites most: 2.3, 2.4, 2.9.

- **`UniqTree`** A canonical tree for each description. `treeW_desc` [M W A J N B R 2c]
- **`UniqTotal`** A canonical tape on the recursive class; the program answers exactly on the class. `canonF_class` [W A J B]
- **`UniqImage`** Which descriptions occur, and canonical tapes inside the class. `attained_iff`, `class_ranks` [M W A J N B R 2c]
- **`UniqStay`** When the tape written from a description is in the class. `tapeD_in` [–]
- **`UniqOut`** The first canonical form can leave the class. `canonG_outside` [W B R 2c]
- **`UniqWay`** The reader by navigation adds no short block. `flat_len` [W A L N B R 2c]
- **`UniqCost`** The cost of a description: a number of rows. `Desc_add_cost` [W B R 2c]
- **`UniqCut`** Small blocks written with pointer rows only. `cutW_word` [M W A L J N B R 2c]
- **`UniqExpo`** No literal block is shorter than its computed length. `leaf_split` [W B R 2c]
- **`UniqMix`** No literal Mixed tape is shorter than the plain tape of its form. `leaf_short` [W B R 2c]
- **`UniqMixed`** A tape without small digits is a literal Mixed tape. `blkW_mixed` [M W A J N B R 2c]
- **`UniqLean`** A word of pointers without waste. `leanR_eval` [W B R 2c]
- **`UniqSrc`** A source is found again from its form, and the shortest canonical tape follows. `canonS_shortest` [W B R]
- **`UniqRead`** A fast reader for literal tapes. `rd_eq` [M W A J R]
- **`UniqLower`** No tree has fewer rows than the cost of its description. `zrows_len` [W B R]
- **`UniqLow`** The second part of this bound: larger letters and the induction. `Wd.lower` [W B R]
- **`UniqShort`** A tree with exactly that many rows. `small_cost` [W B R]
- **`UniqForm`** The shortest canonical form as a program. `src_short` [W B R]
- **`UniqLit`** Literal tapes inside a canonical tape. `lit_lo` [–]
- **`UniqPat`** Where the pointers of a canonical tape go. `tapeD_pt` [–]
- **`UniqBack`** The joint class has shorter tapes than the recursive class. `eps_joint`, `joint_gap` [W B R]
- **`UniqGap`** The same with a tape of the class at the same rank; the difference has no bound. `class_least`, `shorter_both`, `joint_gap_both` [W B R]
- **`UniqHalf`** Outside these cones there are: at ε_(2m) a tape with 2m+7 rows, where the class needs 4m+6. `seed_outside` [W B R]
- **`UniqFar`** These short tapes are outside the class; the least number in the cone is reached. `short_not_class` [W L B R]
- **`UniqNear`** Inside the cones of the chain no tape at ε_f, f < ω^ω, is shorter than the class. `family_eps` [N B R]
- **`UniqFlat`** Words whose links go to the last letter only. `flat_lo` [–]
- **`UniqCalls`** A lower bound for tapes that lead to the class by calls. `path_bound` [C]
- **`UniqTwice`** Two calls that save more than one row, and the bound at the ranks ε_f. `class_flat` [B]
- **`UniqTall`** Upper bounds for the least number of rows in the joint class. `digits_save` [B]
- **`UniqRange`** Below ε_(ω^ω) the joint class is shorter at every rank ε_f except perhaps two. `prefix_save` [B]
- **`UniqMove`** Rows that copy a segment to another place. `move_joint` [B]

### 2.12 Reading a tape: normal forms and unique trees

From the rows alone to the tree, in polynomial time; two trees with the same rows differ by known rewritings. Cites most: 2.5, 2.9.

- **`WqoCore`** Four constructors for words, and the rewritings between them. `Rw_iff` [M W A J R]
- **`WqoCanon`** A canonical form for these rewritings. `Rw_canon` [M W A J R]
- **`WqoRead`** Unique reading of words. `reading` [M W A J R]
- **`WqoForm`** Unique reading of trees. `tree_reading` [M W A J R]
- **`WqoReadEx`** A checked pair for each rewriting. `stub_apart` [–]
- **`WqoNormal`** The normal form of a tape from its rows. `Tr.nf_tape` [M W A J R]
- **`WqoNormalEx`** Normal forms of small tapes, checked by the kernel. `form_not_ranks` [–]
- **`WqoMark`** The rows of a tape are marked in one pass. `StepM.marks` [M W A J R]
- **`WqoParse`** A word is read off its rows. `pw_word` [M W A J R]
- **`WqoStep`** A step is read and a word is checked. `stepOf_iff` [M W A J R]
- **`WqoFac`** The factors of a placed block. `fac_product` [M W A J R]
- **`WqoAmt`** The amount of a canonical word, without markers. `ExaR.snd` [M W A J R]
- **`WqoTop`** The largest step, and why the marker of a closing is forced. `am_top` [M W A J R]
- **`WqoAns`** The choice of markers. `amount_iff` [M W A J R]
- **`WqoLet`** Small blocks, letters and the largest step are found exactly. `letG_some` [M W A J R]
- **`WqoSnd`** Every answer of the amount program comes from a word: the induction. `fl_word` [M W A J R]
- **`WqoSound`** Every answer of the amount program comes from a word. `rpN_tow` [M W A J R]
- **`WqoFind`** The amount program finds every amount: the induction. `flc` [M W A J R]
- **`WqoComp`** The amount program finds every amount. `comp_mk` [M W A J R]
- **`WqoEv`** The amount program without repeated work. `ev_eq` [M W A J R]
- **`WqoSxd`** Products of small blocks and letters, with a table. `sxL_spec` [M W A J R]
- **`WqoCls`** One level of the test for the class. `rowN_tree` [M W A J R]
- **`WqoClass`** A test for the class that reads the normal form. `cl_tree` [M W A J R]
- **`WqoClassEx`** Examples for markers and the class test. `finds` [–]
- **`WqoAsk`** The test from the normal form, with a table. `lev_congr` [M W A J R]
- **`WqoTb`** All answers of the literal tests in one table, polynomially many calls. `fillB_spec` [M W A J R]
- **`WqoTrb`** Tree and description of a tape, with a bound on all literal tests. `tbsOf_calls` [M W A J R]
- **`WqoPick`** A tree is found for each tape of the class. `pickTr_iff` [–]
- **`WqoMkw`** The word of a computed amount. `kid_cat` [C]
- **`WqoMkt`** The tree of a tape as a program. `treeOf_spec` [M W A J R]
- **`WqoMk2`** This builder without repeated work. `fl_of` [C]

### 2.13 Coverings: an order by structure on classes of tapes

Relations that can be decided, imply the order of the ranks, and are well-quasi-orders. Cites most: 2.9, 2.11, 2.15, 2.16.

- **`WqoSyn`** An embedding of the trees of the recursive class. [A 2c]
- **`WqoOrder`** It is reflexive and transitive. `Wd.le_trans` [2c]
- **`WqoMono`** It implies the order of the ranks. `Wd.le_act` [2c]
- **`WqoKruskal`** It is a well-quasi-order (Kruskal's theorem with gap condition). `Wd.le_wqo` [W A 2c]
- **`WqoEx`** Both parts together, and why words must not go into parts and letters. `good_pair` [–]
- **`WqoTape`** The covering of tapes, through canonical trees. `cov_trees` [C]
- **`WqoTapeEx`** Examples for the covering of tapes. `cov_not_ranks` [–]
- **`WqoFine`** A finer order that looks at the normal form. `covF_wqo` [C]
- **`WqoForce`** What a relation on tapes can keep of the embedding of trees. `Tr.grow` [–]
- **`WqoVemb`** An embedding of terms over any family of epsilon letters. `emb_wqo` [A 2c]
- **`WqoVcls`** The covering `covP` on `OrdP` and `OrdZ`. `covP_wqo` [A 2c]
- **`WqoVpts`** An embedding of the terms with points. `Tm.le_wqo` [W A 2c]
- **`WqoVwide`** The covering `covW` on `OrdW`. `covW_wqo` [W A 2c]
- **`WqoVboth`** The two coverings on `OrdP`: where they agree and where not. `both_low` [A 2c]
- **`WqoVanti`** Tapes that are not covered although their ranks are ordered. `mx_anti` [–]
- **`WqoVpre`** Relations on tapes that contain the prefixes. `prefix_forces` [–]
- **`WqoVrow`** Below ε₀ the covering is an embedding of rows. `rowEmb_iff` [–]
- **`WqoLow`** The covering `covL` with one more clause; it contains the others if letters agree. `ll_wqo` [W A 2c]
- **`WqoZscr`** The script of a word without waste. `read_lean` [2c]
- **`WqoZnote`** Notations and scripts as terms. `rS_pr` [2c]
- **`WqoZmix`** The diagram of a tape without waste. `mix_read` [2c]
- **`WqoZcov`** The covering of Mixed diagrams implies the embedding of terms. `shape_ll` [2c]
- **`WqoZtree`** **One relation**: on the recursive class `covL` contains the other coverings. `covL_joins` [2c]
- **`WqoZlow`** How far `covL` is from the order of ranks and the other relations; sharp bounds. `covL_below` [–]

### 2.14 Orders read from the rows of tapes in the chain cones, and the gap theorem

Embeddings of rows with a condition on the gaps. Below C such an embedding implies the order of the ranks; the gap theorem makes it a well-quasi-order. Cites most: 2.3, 2.4, 2.10, 2.20.

- **`TreeGap`** **The gap theorem for finite ordered trees**, in one file over mathlib. The theorem is known (Kříž). `TreeGap.gap_theorem` [2c T]
- **`TreeGapRows`** The form for maps of rows follows from that file. `gap_rows` [2c]
- **`WqoGapSeq`** Good sequences without transitivity. `WqOn.hom` [W 2c]
- **`WqoGapCode`** Shapes of nodes with holes. `rel_mp` [W 2c]
- **`WqoGapDer`** What is left of a shape if one element is avoided. `der_cover` [W 2c]
- **`WqoGapNest`** Trees of shapes with finite labels at the holes are well-quasi-ordered. `nest` [W 2c]
- **`WqoGapTop`** Finite ordered trees with edge labels in ℕ ∪ {⊤}. `gp_wq` [W 2c]
- **`WqoGapBranch`** Embeddings that keep branches apart, finite labels. `gs_wq` [W 2c]
- **`WqoGapMap`** The gap theorem for maps of rows, labels in ℕ ∪ {⊤}. `gap_thm` [W 2c]
- **`WqoGapCone`** A structural well-quasi-order on all names below C. `names_wqo` [W 2c]
- **`WqoGordMin`** A minimal bad sequence for relations with a gap condition. `min_gap` [W 2c]
- **`WqoGordNode`** Trees with labels from a well-order at the vertices. `gord` [W 2c]
- **`WqoGordTree`** The gap theorem for finite ordered trees, labels in a well-order. `em_wq` [W 2c]
- **`WqoGordRow`** The same for maps of rows. `gap_rows` [W 2c]
- **`OpsEdgeLaw`** A law with a bound on the tapes below the seed. `CoreL.cop` [W N 2c]
- **`OpsEdgeStep`** The steps keep this law. `TameL.step` [W N 2c]
- **`OpsEdgeCount`** The law allows only exponentially many tapes. `code_inj` [N]
- **`OpsEdgeMain`** The number of names with k rows grows exponentially exactly below the seed. `pair_count` [W N 2c]
- **`OpsNestSeq`** Standard sequences of pairs (depth, number). `SL.copy` [W 2c]
- **`OpsNestLaw`** Depth and number of a row; copies keep the law. `NL.cop` [W 2c]
- **`OpsNestStep`** The steps keep the order of the subtrees. `NestL.step` [W 2c]
- **`OpsNestMap`** Maps with the gap condition do not decrease standard sequences. `RMap.trans` [W 2c]
- **`OpsNestWqo`** Such maps are a well-quasi-order for bounded numbers. `rmap_wqo` [2c]
- **`OpsNestEmb`** Embeddings of the rows of tapes. `NestL.not_lx` [W 2c]
- **`OpsNestMain`** **A structural well-quasi-order** below each bound under C, and it implies the order of the ranks. `nest_rank`, `nest_wqo` [W 2c]
- **`OpsNestAnti`** Below C as a whole there is an infinite antichain for this relation. `nest_antichain` [2c]
- **`OpsNestCov`** This relation and the covering `covP`: neither contains the other. `cov_not_nest` [–]
- **`OpsLiftEmb`** A wider relation in which the level of a row may grow. `LiftL.not_lift` [W 2c]
- **`OpsLiftLaw`** A law for the label of a row; copies keep it. `HL.cop` [W 2c]
- **`OpsLiftStep`** The steps keep this law. `LiftL.step` [W 2c]
- **`OpsLiftUp`** What stands above a row is not larger than above an earlier row of smaller number. `LiftL.su` [W 2c]
- **`OpsLiftMap`** Maps of rows that may raise the number. `UMap.not_lx` [W 2c]
- **`OpsLiftMain`** The wider relation implies the order of the ranks below C. `lift_rank`, `liftC_ord` [W 2c]
- **`OpsLiftStat`** The gap statement for finite ordered trees, as a definition. `gap_law` [W 2c]
- **`OpsLiftGap`** The wider relation is a well-quasi-order if the gap statement holds. `lift_wqo` [W 2c]
- **`OpsLiftAnti`** An infinite antichain of names below C, if maps must keep kind and level. `names_antichain` [2c]
- **`OpsHighLaw`** A law for the rows of all tapes of the chain cones, without a bound. `JL.round` [W 2c]
- **`OpsHighStep`** The steps keep it. `Lw.step` [W 2c]
- **`OpsHighTree`** The rows of such a tape as a tree. `Lw.par` [W 2c]
- **`OpsHighWqo`** The wider relation is a well-quasi-order on all chain cones. `lift_wqo_all` [W 2c]
- **`OpsHighV`** The laws of tapes that end with a row V. `LiftL.suc` [W 2c]
- **`OpsHighRank`** The wider relation below C, rows V included, up to one exception. `lift_rank_V` [W 2c]
- **`OpsHighRel`** A relation for all tapes below C, and which laws stop at C. `relV_rank` [–]
- **`OpsHighOrd`** The order of all tapes of the chain cones, read from the rows. `dl_iff` [–]

### 2.15 The wider classes `OrdW`, `OrdC`, `OrdA`

Trees whose letters are blocks of any rank, their terms, readers and arithmetic. Cites most: 2.3, 2.6, 2.9, 2.16.

- **`WqoWsy`** Trees with blocks as letters: syntax. `ofD_spec` [M W A J R 2c]
- **`WqoWbl`** Their ranks. `Bl.reads` [M W A J R 2c]
- **`WqoWnew`** Letters of any rank give new ranks. `not_closed` [M W A J R 2c]
- **`WqoWrd`** Unique reading. `wide_reading` [M W A J R]
- **`WqoWtm`** Terms for the ranks. `At.inj` [M W A J R 2c]
- **`WqoWix`** The index of an epsilon number relative to a step. `outA_spec` [M W A J R 2c]
- **`WqoWar`** Sums and powers on these terms. `Tm.eps_form` [M W A J R 2c]
- **`WqoWatt`** Which exponents the blocks have: a necessary test. `Bl.att` [M W A J R 2c]
- **`WqoWwri`** A block for each exponent that passes the test; so the image is known exactly. `wT_ex` [M W A J R 2c]
- **`WqoWdec`** The wider class of blocks is decidable. `rdX_iff` [M W A J R 2c]
- **`WqoWex`** A new rank below the seed; checks by evaluation. `low_new` [–]
- **`WqoXar`** These terms as terms over a family of epsilon numbers. `toW_spec` [M W A J R 2c]
- **`WqoXcls`** **`OrdW`**: the joint class over the wider blocks; decidable, with terms. `ordP_ordW` [M W A J R 2c]
- **`WqoXops`** Ranks and arithmetic of `OrdW`. `ordW_ranks` [M W A R]
- **`WqoXlow`** The ranks of `OrdW` lie below the height. `rankW_height` [M W A J R]
- **`WqoXout`** `OrdW` against `OrdP`, `OrdK` and `OrdC`. `stubP_out` [M]
- **`WqoXleast`** The ranks of `OrdW` are a least set. `rankW_least` [C]
- **`WqoXfast`** The test for `OrdC` with fast readers. `leafCF_eq` [M W J R 2c]
- **`WqoYprog`** A reader for the wide blocks that follows the rows: the program. `expQF_eq` [M W A J R]
- **`WqoYwrd`** Its answers on words are right. `wdB_snd` [M W A J R]
- **`WqoYcmp`** It loses no reading of a word. `wdB_cmp` [M W A J R]
- **`WqoYblk`** It gives the exponent of every wide block. `blB_cmp` [M W A J R]
- **`WqoYrun`** Programs for `OrdW` that run. `valWF_eq` [M W A J R]
- **`WqoYall`** **`OrdA`**: one class that contains `OrdW` and `OrdC`. `ordA_ranks` [M W J R]
- **`OpsCone`** **`OrdC`**: one class for `OrdP` and `OrdK`. `ordK_ranks`, `ordC_ranks` [M W A L J N R 2c]
- **`OpsMeet`** Comparison in `OrdC`, by names and by terms. `cmpC_spec` [M W R]
- **`OpsNames`** Names for the tapes of `OrdC`, relative to a table of epsilon numbers. `nameCl_sound` [M W A R 2c]
- **`OpsNew`** A tape of `OrdC` outside `OrdK` and `OrdP`. `newT_spec` [M]

### 2.16 The joint class: sum, product, power, canonical tapes

`OrdZ` is the closure of the recursive class; `OrdP` adds products and powers of blocks. Cites most: 2.3, 2.6, 2.9, 2.10, 2.15.

- **`OpsTerm`** Normal terms for the ranks of `OrdZ`. `OrdZ.good` [M W A J N R 2c]
- **`OpsTape`** A tape for every normal term, and when it lies in `OrdZ`. `tapeZ_in` [M W A J N B R 2c]
- **`OpsArith`** Sum, product and power of two tapes of `OrdZ`. `mul_rank_iff` [J]
- **`OpsCanon`** A canonical tape for every tape of `OrdZ`. `canonZ_in` [A J N]
- **`OpsEx`** Examples: canonical tapes need not be shortest. `four_short` [–]
- **`OpsBlock`** Blocks closed under products and powers, and their reader. `expP_reads` [M W A J R 2c]
- **`OpsTab`** This reader with a table. `expY_eq` [–]
- **`OpsClass`** **`OrdP`**: the joint class over these blocks; decidable, with terms. `ordP_ranks` [M W A J R 2c]
- **`OpsClosed`** Comparison, canonical tapes and arithmetic on `OrdP` for all pairs. `cmpP_spec` [C]
- **`OpsPlace`** `OrdP` against the other classes. `ordP_ordK` [M J]
- **`OpsCountMap`** **How the seven classes lie to each other**, every "no" with a tape. `class_map` [M W J R]
- **`OpsCountClosed`** Under which operations the classes are closed. `call_out` [W R]
- **`OpsCountFive`** The classes are closed under rule 5. `tree_five` [C]
- **`OpsCount`** The list of all valid tapes with a given number of rows. `tapes_iff` [M W P J R 2c]
- **`OpsCountOnce`** Each stands once in the list; the numbers up to six rows. `tapes_nodup` [C]
- **`OpsCountFour`** The classes on the valid tapes with at most four rows. `three_in` [M W J R]
- **`OpsCountForm`** Beginnings of tapes that are not stable, completed. `completed_stable` [P 2c]
- **`OpsCountStay`** Beginnings that keep a tape outside all classes. `stays_out` [M]
- **`OpsCountLoose`** Unstable beginnings, the tapes with five rows. `holds_completed` [C]
- **`OpsCountNine`** Nine more unstable beginnings outside `OrdA`. `nine_out` [–]
- **`OpsCountNf`** Whether a term of the wider blocks is normal is decided. `nfA_iff` [–]
- **`OpsReach`** The tapes that calls reach from `OrdA`. `far_spec` [W]
- **`OpsReachComp`** They are recursively enumerable; a comparison on them. `far_re` [W]
- **`OpsReachEx`** Tapes with a known rank outside `OrdA`, one with 7 rows. `sevenT_spec`, `farQ_spec` [W R]

### 2.17 Names as ordinals: arithmetic without hypotheses

The canonical names form a decidable linear order, isomorphic to the ordinals below the height H. Cites most: 2.3, 2.4, 2.10.

- **`OpsUnique`** Canonical names, and canonical tapes on `OrdK`. `canon_all` [M W A L J N R 2c]
- **`OpsNam`** The names as a linear order with sum, ·ω, subtraction and predecessor. `ord_add` [W A L J N 2c]
- **`OpsLaw`** The laws of this arithmetic as equations between names. `add_left_cancel'` [A L J N]
- **`OpsNamTape`** The arithmetic on tapes of `OrdK`. `tapeC_canon` [W A L N 2c]
- **`OpsPart`** Additive parts of a name. `indec_iff` [A L J N]
- **`OpsNsum`** The natural sum on names. `cnt_nsum` [N]
- **`OpsQuot`** Division with remainder by ω and by n. `indec_small` [A N]
- **`OpsPartTape`** Parts, natural sum and division on tapes of `OrdK`. `indecK_spec` [–]
- **`OpsInv`** Below ε₀: from names and tapes to notations. `noteN_iff` [–]
- **`BasesHsum`** Laws of the natural sum on ordinals. `hsum_pow` [N]

### 2.18 Sequences x[n], Hardy and fast-growing functions

The calls of a limit tape give a sequence for its rank; the names carry one system of such sequences. Cites most: 2.3, 2.4, 2.17.

- **`OpsFund`** The sequence of a limit name; one sequence for all limit tapes in chain cones. `cone_total` [W A L N R 2c]
- **`OpsFundEx`** The sequence at ω^ω, and two sequences outside the chain cones. `fs_omW` [A L]
- **`OpsFundSum`** The sequence of sums and of multiples of ω. `fs_add` [A L N]
- **`OpsSys`** Hardy and fast-growing functions along any system of sequences. `odown_seq` [W A L N R 2c]
- **`OpsHardy`** Hardy and fast-growing functions on names. `fs_add_fails` [A L N]
- **`OpsConeRun`** Sequences, Hardy functions and runs in the cone of any root. `run_hardy` [W A L N R 2c]
- **`OpsCall`** The calls of literal blocks. `MP.layer` [A L]
- **`OpsBlockCall`** The calls of the blocks below ε₀. `pTape_does` [L N]
- **`OpsNote`** The sequences of mathlib's `ONote` as a system below ε₀. `mf_bach` [L N]
- **`OpsLate`** The shift between two systems of sequences. `tower_law` [L N]
- **`OpsNoteLaw`** The sequences of names below ε₀ and those of `ONote`. `fs_mathlib` [L]
- **`OpsNoteFast`** The fast-growing functions of names and mathlib's `fastGrowing`. `mathlib_le_fast` [L]
- **`OpsCoefFun`** From which argument on the functions below ε₀ are ordered. `down_coef` [A L N]
- **`OpsNormLt`** The same at all names, by the number of rows. `lt_norm` [A L]
- **`BasesNsumRun`** Hardy functions at natural sums. `fs_indec` [N]
- **`OpsSlow`** Slow-growing functions. `gO_mono` [C]
- **`OpsSlowName`** Slow-growing functions on names. `slow_lt` [A L]
- **`OpsSlowEx`** The rows of calls and the slow-growing values, on examples. `rows_omega` [C]
- **`WqoEname`** The sequences of the names at epsilon numbers. `fs_eps0` [A]
- **`WqoEcall`** The calls of a block under a layer, a letter, and the epsilon step. `later_or_first` [A]
- **`WqoEcut`** The calls of the literal letters of canonical tapes. `cutW_does` [A]
- **`WqoEdesc`** The calls of the canonical tapes of descriptions. `seqE_call` [A]
- **`WqoEterm`** The sequence of a term, as a term. `seqD_call` [A]
- **`WqoEwide`** These terms are normal, and when they are ranks of `OrdW`. `seqD_nt` [–]
- **`WqoEex`** Calls lead outside the classes; examples. `seed_out` [W A]
- **`WqoEgap`** Between the fixed points ζ_m there are other fixed points of ε. `fix_between` [–]
- **`WqoFseg`** Letters after an absorbed epsilon step. `SegFrame.keep` [C]
- **`WqoFwalk`** The sequences at ε_x from a base up to the next fixed point of ε. `FreeBase.succ` [C]
- **`WqoFzeta`** The sequences at ε_x for x below ζ_0. `fs_eps_succ` [C]
- **`WqoFprog`** The index of ε_x[n] as a program, for x below ζ_0. `shiftIx_ord` [–]
- **`WqoFex`** Examples for these sequences. `ex_jump` [C]

### 2.19 How long a tape runs

Rules are applied with a counter until two rows are left. Cites most: 2.3, 2.17, 2.18.

- **`OpsRun`** Every run of a ranked tape ends; the final counter is a Hardy function of the rank. `run_ends` [A L N R]
- **`OpsRunName`** Runs of the chain tapes by names. `run_name` [L]
- **`OpsNoteRun`** Runs of tapes of rank below ε₀ and the fast-growing functions. `run_mathlib` [L]
- **`OpsUpper`** An upper bound if all steps raise the counter. `hG_fO` [L N]
- **`OpsCoef`** The largest coefficient and the height of a rank below ε₀, and the rows of a tape. `coef_rows` [L N]
- **`OpsLogRun`** Bounds with the logarithm of the rank and no unknown constant. `coef_entry` [–]
- **`OpsIndex`** The exact index of runs at ranks with a finite exponent. `run_index` [C]
- **`OpsStretch`** How long the rules 2 and 5 can go on. `cost_copy` [L N]
- **`OpsChainRun`** An explicit bound for runs in the chain cones. `stretch_chain` [L N]
- **`OpsNormStep`** No copying step ends with a pointer to row 3. `copy_last` [N]
- **`OpsLongest`** The longest run for a number of rows. `top_eps0` [L N]
- **`BasesPlay`** Finitely many tapes with one counter: the greatest final counter. `play_greatest` [N]
- **`BasesLeast`** The least final counter of finitely many tapes. `play_sim` [–]
- **`WqoPlay`** Taking the greatest last part first gives this least counter, on tapes. `greedy_tapes` [–]
- **`BasesHydra`** Many names with one counter, k+1 copies at the counter k. `hyd_between` [–]
- **`BasesCopy`** Runs with k+1 copies: the greatest final counter for every name. `copy_list` [–]
- **`BasesCopyList`** The same for lists of names, in every order. `order_only` [–]
- **`BasesDuoRank`** The rank of finitely many tapes played together is a natural sum. `rank_of` [N]
- **`BasesCutB`** The rank if at most b points are put back. `IsRk.cutB` [–]

### 2.20 The least number of rows of a rank, and counting names

In the chain cones every rank has a shortest tape; how many names have k rows. Cites most: 2.3, 2.4, 2.6, 2.10, 2.17, 2.18.

- **`OpsRows`** The least number of rows at every rank below ε_(ω^ω). `prefix_least` [W A L N 2c]
- **`OpsNorm`** The least number of rows as a function on names, with a tape that has it. `rowsC_least` [W A L N 2c]
- **`OpsNormLaw`** Its laws for sums, products and next epsilon numbers. `rowsC_mulW` [A L N]
- **`OpsRowNorm`** The rows of a tape bound the argument from which its rank is passed. `prefix_max` [A L N 2c]
- **`OpsNormFin`** Only finitely many names have a given number of rows; a bound. `names_fin` [N]
- **`OpsGrowCone`** Which rows can follow a tape of a chain cone. `Nx.back` [W N 2c]
- **`OpsGrowStep`** The steps on lawful tapes with their results. `step_FS_at` [W N 2c]
- **`OpsGrowSetup`** Tapes with many heads to choose from. `setup` [W N 2c]
- **`OpsGrowFast`** The number of names with k rows grows faster than every a^k. `numC_many` [N 2c]
- **`OpsGrowMulti`** Multisets counted by weight: a recursion. `bag_rec` [N]
- **`OpsGrowTerm`** Normal terms as multisets of exponents. `terms_bag` [N]
- **`OpsGrowValue`** The numbers of names with k rows below ε₀ and below ε_(ω^ω). `count_e0` [N]
- **`OpsGrowCount`** The same numbers by a recursion on the exponents. `lN_step` [N]
- **`OpsGrowPart`** The recursion at all ranks, and partition numbers. `numC_rec` [N]
- **`OpsGrowRate`** How fast these numbers grow. `le_e0` [N]

### 2.21 The programs are computable in the sense of mathlib

`Computable` and `Partrec` for the programs of the library. Cites most: 2.3, 2.4, 2.6, 2.9, 2.15.

- **`MainComp`** **The known cases of the main question**: one partial recursive function names the ranks on `OrdK`; tests for `OrdK` and `OrdC`. `names_named`, `names_ordK`, `ordK_test` [M W R 2c]
- **`MainCompWide`** Tests for `OrdW` and `OrdA`, and one partial recursive comparison of ranks. `ordW_test`, `ordA_test`, `compare_ranks` [M W R]
- **`MainCompCore`** Computability relative to a function, and a recursion theorem. `fix` [M W A P L J N R 2b 2c]
- **`MainCompTac`** A tactic that proves computability of a program from its text. It leaves no trace in the proofs. `ndrec_const` [M W A P L J N R 2b 2c]
- **`MainCompLib`** Rules for numbers, Booleans, options and lists. `RC.getLast` [M W A P L J N R 2b 2c]
- **`MainCompMore`** Rules for iteration and searches in lists. `RC.iter` [M W A L J N R 2b 2c]
- **`MainCompRec`** Recursive data types get computable codes. `inv_comp` [M W A J R 2b 2c]
- **`MainCompType`** Codes for the data types of the programs. `c_Line_body` [M W A P L J N R 2b 2c]
- **`MainCompTree`** Codes for the trees of the recursive class. `descSz_idx` [M W A J R 2b 2c]
- **`MainCompWideType`** Codes for the types of the wide blocks. `wtmSz_at` [M W A J R]
- **`MainCompHand`** Some programs in a form the tactic can follow. `dnP_eq` [M W A J R 2b 2c]
- **`MainCompRaw`** The rules and the walks are computable. `c_epsStep` [M W A P L J N R 2b 2c]
- **`MainCompTab`** Tapes, copies, comparison of terms, and the table are computable. `c_Calc_Gen_Wd_wide` [M W A P L J N R 2b 2c]
- **`MainCompSyn`** The syntax of the recursive class is computable. `c_Calc_Gen_sameS` [M W A P L J N R 2b 2c]
- **`MainCompRead`** The readers are computable. `c_Compose_lst` [M W A L J N R 2c]
- **`MainCompSearch`** The searches are computable. `c_Calc_Gen_Count_tapes` [M W P J R]
- **`MainCompName`** The operations on names and the translator are computable. `r_Calc_Gen_nameCl` [M W A P L J N R 2c]
- **`MainCompWidePlain`** The wide reader and the comparisons in a plain form, equal to the fast ones. `wdT_eq` [M W A J R]
- **`MainCompWideProg`** The wide reader and the comparisons are computable. `r_Comp_cmpG'` [M W A J R]

### 2.22 One measure: names for measures, and comparison of iterates

Stage 3. All statements are about given normal measures; none is shown to exist.

- **`MainMeasNames`** Every normal measure below U in Mitchell's order has a name, and names are compared. `same_iff`, `below_iff` [3]
- **`MainMeasRank`** The Mitchell rank of a name. `rankIso` [3]
- **`MainMeasCount`** How many measures lie below a normal measure. `card_pred_le` [3]
- **`MainMeasCanon`** What "least" and "canonical" names of a measure can mean. `smaller_domain` [3]
- **`MainMeasTwoUlt`** Mitchell's order is membership in the ultrapower. `mitchell_iff_mem` [3]
- **`MainMeasTwoRank`** Ordinals that have one function over all normal measures. `Canon.eq_iff` [3]
- **`MainMeasTwoAbs`** When one name of a measure is right over all measures above it. `absolute_of_few`, `no_absolute_of_rank` [3]
- **`MainMeasCalcPat`** Finite patterns of points in an iterate: each occurs if there are enough indices, and has a least copy along a well-order. `recover_iter`, `occurs_iff`, `least_copy` [F 3]
- **`MainMeasCalcName`** Finite names for points of the iterates: normal form and a primitive recursive comparison. `named_iff_free`, `nlt_iff`, `nlt_primrec` [F 3]
- **`MainMeasCalcIter`** The points of the iterates of the order structure. `ext_pt` [F 3]
- **`MainMeasCalcMove`** Patterns with partial maps between their points: here least copies can fail to exist. `not_along_nat`, `no_least_copy` [F 3]
- **`MainMeasMovOrd`** Patterns with partial maps along an ordinal: occurrence in terms of ordinal arithmetic; the least ordinal along which one occurs. `moves_iff` [F 3]
- **`MainMeasMovDeg`** Whether such a pattern occurs along ω^r is a finite search. `pow_iff` [–]
- **`MainMeasMovNat`** Its minimal copies along ω are finitely many, below a known bound, and are listed by a program. `minCopies_iff`, `one_mover`, `minCopies_below` [F 3]
- **`MainMeasMovProg`** These programs are primitive recursive. `minCopies_primrec` [F 3]
- **`MainMeasSumGame`** Types of tuples of ordinals with order and addition, by games of k moves. `prod` [3]
- **`MainMeasSumDef`** Every ordinal below θ with a definition from < and + without parameters lies below ω^(ω^ω). `isolated_lt` [3]
- **`MainMeasSumOrder`** The club filter decides the relations definable from < and +; so there is a structure with a measure that has addition. `add_mem` [3]
- **`MainMeasSumFn`** Its functions: at almost all points of the form x·c + g(s). `tv_lt` [3]
- **`MainMeasSumName`** Every point of its iterates has a finite name. `all_named` [3]
- **`MainMeasSumComp`** Normal form and comparison of these names, both primitive recursive. `cmp_iff`, `cmp_primrec` [3]
- **`MainMeasSumRec`** A map between the iterates is a shift iff it keeps sums, the maps x ↦ x·ω^(ω^j), 1 and the closed points; the last three conditions are needed. `recover_plus` [3]
- **`MainMeasSumFin`** Finitely many of these maps are not enough. `finite_not_enough` [3]
- **`MainMeasPatLin`** Small vectors of natural numbers with the same comparisons of sums. `small_vec` [3]
- **`MainMeasPatTab`** Order and sums of finite tables of powers of ω, read by a finite automaton. `lt_run` [3]
- **`MainMeasPatPt`** Patterns of points with order, sums, closed points and 1, given by tables. `exists_table` [3]
- **`MainMeasPatPress`** Below every copy of such a pattern along ω there is one from a finite list; all infinite index orders carry the same patterns. `same_infinite` [3]
- **`MainMeasPatLow`** With sums a pattern can fail to have a least copy; it has finitely many minimal ones along ω. `three_no_least`, `least_without_sums` [3]
- **`MainMeasPatProg`** Occurrence of such patterns and the list of their minimal copies are primitive recursive. `occursFin_iff`, `minCopies_iff`, `minCopies_primrec` [3]
- **`MainMeasExpInd`** Points that are not sums of smaller ones; the maps x ↦ x·ω^(ω^j) and the order. `ind_iff` [3]
- **`MainMeasExpPress`** Tables for patterns with these maps. `tab_mul` [–]
- **`MainMeasExpPow`** The exponents in the names can be made small as well. `low_pow` [–]
- **`MainMeasExpLow`** With these maps too all infinite index orders carry the same patterns, and along ω there are finitely many minimal copies. `alk_orders` [–]
- **`MainMeasExpMin`** Patterns that name all their parts and order them have a least copy. `least_full` [3]
- **`MainMeasExpAgree`** These least copies have the same names along all well-orders that carry one. `least_agree` [–]
- **`MainMeasExpClo`** Every pattern lies in such a closed one, without loss of copies. `ty_full` [–]
- **`MainMeasExpComp`** Closing is a program; the finite patterns with all these maps recover the shifts. `clo_primrec` [–]
- **`MainMeasExpProg`** Occurrence, minimal copies and the least copy, if there is one, are primitive recursive, for these maps too. `occ_iff` [–]
- **`MainCoitIterate`** A small structure with one normal measure, iterated θ times. `type_iter` [3]
- **`MainCoitCompare`** Two such structures agree at a regular uncountable θ if they have fewer than θ functions; false at θ = ℵ₁ with ℵ₁ functions. `size_needed`, `compare` [3]
- **`MainCoitPartStructure`** A structure with a measure on its own sets only. `ext_seed` [3]
- **`MainCoitPartFilter`** The iterated quantifier of a filter. `fusion` [3]
- **`MainCoitPartIterate`** When its iterates are well-founded. `Measured.wellFounded` [3]
- **`MainCoitPartCompare`** The comparison for these structures. `Measured.compare` [3]
- **`MainCoitPartClub`** Structures whose sets are decided by the club filter. `measured_common` [3]
- **`MainCoitPartGap`** Ordinals that agree up to ω^k, a tool for the example. `E_add` [F 3]
- **`MainCoitPartOrder`** An example whose measure is not total. `order_compare` [F 3]
- **`MainCoitPartTotal`** Total measures are a special case. `compare_total` [–]
- **`MainCoitPartExamples`** No total measure on ω₁; an example with iterates that are not well-founded. `no_total_measure` [3]
- **`MainCoitTwoParam`** Names with parameters. `names_choice` [3]
- **`MainCoitTwoIterate`** The iterate with its image measure is a structure of the same kind. `rich_of_choice` [3]
- **`MainCoitTwoSum`** Iterating along I + J is iterating twice. `fubini` [–]
- **`MainCoitTwoLevel`** Levels of a hierarchy of sets of ordinals over a predicate. `level` [3]
- **`MainCoitTwoLong`** Structures with sets of ordinals: Łoś's theorem, and one iterate is an initial part of the other. `Long.initial_part` [3]
- **`MainCoitTwoAttach`** Such structures above any structure with definable choice. `attach_obeys` [3]
- **`MainCoitTwoExamples`** Examples for the iterate as a structure. `bare_not_rich` [–]
- **`MainCoitSigBounded`** Bounded formulas. `bdd_initial` [3]
- **`MainCoitSigShort`** Łoś's theorem and the initial part for bounded formulas only. `Short.initial_part` [3]
- **`MainCoitSigLadder`** An example where only this bounded version applies. `ladder_not_long` [3]
- **`MainCoitSigDeriv`** A hierarchy of limits over the club filter. `der_iff` [3]
- **`MainCoitSigPair`** Pairs of ordinals are enumerated by limit ordinals. `g_le` [3]
- **`MainCoitSigClosure`** A hierarchy that is closed under definability. `T_rule` [3]
- **`MainCoitSigNext`** The definable subsets of a closed level appear before the next closed level. `next_level` [3]
- **`MainCoitLevDef`** The constructible hierarchy over a predicate. `lev_succ` [3]
- **`MainCoitLevIn`** A hierarchy of sets of ordinals is an element of a constructible level shortly above. `graph_mem` [3]
- **`MainCoitLevCalc`** Definable relations without writing formulas. `Dt.num` [3]
- **`MainCoitLevPair`** Pairing inside the hierarchy, and closed ordinals below a regular cardinal. `Fnc.pr` [3]
- **`MainCoitLevRec`** A definable recursion can be carried out inside the hierarchy if there is room above. `upto_num` [3]
- **`MainCoitLevStep`** Truth in the constructible levels as such a recursion. `step_def` [3]
- **`MainCoitLevName`** Names below a closed ordinal denote exactly the sets of the levels. `definable` [3]
- **`MainCoitLevAmple`** Ordinals with room for the recursion ("ample"): all uncountable cardinals, and many others. `ample_card` [3]
- **`MainCoitLevSame`** Up to an ample ordinal the hierarchy and the constructible levels have the same sets of ordinals. `Short.iterate_sets`, `same_sets` [3]
- **`MainCoitLevMeasure`** A normal measure on all subsets gives starting structures for every such hierarchy. `measure_initial` [–]
- **`MainCoitInnCode`** Numbers for tuples, substitution and least values inside the hierarchy. `Fnc.cod` [3]
- **`MainCoitInnMeas`** A measure for the sets of its own hierarchy only: the exact condition for a structure with a measure. `IsMeasure.section_def` [3]
- **`MainCoitInnShort`** Two such structures: with well-ordered iterates the shorter one is an initial part of the longer one. `inner_initial`, `inner_iff`, `inner_sets` [3]
- **`MainCoitInnNormal`** Such a measure is complete for sequences inside; normal measures on all subsets are examples. `IsMeasure.complete` [–]
- **`MainCoitInnLong`** The starting structure may be longer than θ. `inner_long` [3]
- **`MainCoitLitLev`** Definable relations over the constructible levels; replacing the predicate by one on subsets of κ. `Dl.cut` [3]
- **`MainCoitLitTup`** Relations between ordinals as sets of tuples in the levels. `dt_dl` [3]
- **`MainCoitLitNormal`** "Normal measure of L_δ[V]" without numbers of sets, and its agreement with the condition above. `normalAt_iff` [3]
- **`MainCoitLitClub`** Such a measure is complete for sequences in L_δ[V]; examples, among them the club filter at the length of an iterate. `NormalAt.complete` [3]
- **`MainCoitLitUni`** Relations given by one formula at all levels. `ulim` [3]
- **`MainCoitLitLos`** Such relations pass to the iterate. `move` [3]
- **`MainCoitLitLong`** The length of the iterate of an ample structure is ample; its sets without a condition on the length. `iter_ample`, `iter_sets` [3]
- **`MainCoitLitGood`** Truth of names is given by one formula at all levels. `ustep` [3]
- **`MainCoitLitBin`** Membership and equality of named sets pass to the iterate. `exists_rdy` [3]
- **`MainCoitLitGraph`** The function from names to sets is an element of the levels. `nam_graph` [3]
- **`MainCoitLitKap`** The iterate sends κ to θ; inclusion of named sets passes to it. `jc_kappa` [3]
- **`MainCoitLitFun`** Functions that are elements of L_δ[V], given by names. `sfun_of_num` [3]
- **`MainCoitLitSet`** The iterate of (L_δ[V], ∈, V) is a constructible level over the club filter. `set_iterate`, `set_initial` [3]
- **`MainCoitLitWf`** Its iterates are well-founded if those along countable orders are; an example. `set_iterate_of_countable` [3]
- **`MainCoitStepFm`** Bounded formulas about sets inside a structure with membership and a predicate. `prZ` [3]
- **`MainCoitStepDef`** Functions with a bounded definition from functions in L_δ[V] are in L_δ[V]. `sfun_def` [3]
- **`MainCoitStepSec`** Sections of such functions, and which subsets of the image of κ an iterate contains. `sfun_sep` [3]
- **`MainCoitStepLos`** Łoś's theorem for bounded formulas in the iterates, and the maps between them. `los` [3]
- **`MainCoitStepUlt`** Definitions: ultrapower and iterated ultrapower of a structure by its own predicate; such an iteration is unique. `iter_unique` [3]
- **`MainCoitStepSucc`** One more index is one more ultrapower. `siter_succ` [3]
- **`MainCoitStepIter`** So the iterates along orders are the iterated ultrapowers of (L_δ[V], ∈, V). `siter_isIter`, `iterated_ultrapower`, `iterated_compare` [3]
- **`MainCoitWeakSize`** If a has at most |κ| elements, so has the level L_a[V]. `few_lev` [3]
- **`MainCoitWeakDef`** A game on κ: one player gives sets and functions, the other decides them by growing filters. `answers_of_measure` [3]
- **`MainCoitWeak`** If the first player has no winning strategy, there is a normal measure of some L_δ[V] with well-founded iterates. `exists_level_card` [3]
- **`MainCoitWeakLong`** Under 2^κ = κ⁺ the game of length κ⁺ gives a normal measure on all subsets. `answers_iff_measure` [3]
- **`MainCoitGameDist`** A distributive order with a system of filters answers in this game. `FilterSys.answers` [3]
- **`MainCoitGameIdeal`** A normal ideal with distributive positive sets gives such a system. `NormalFilter.answers`, `exists_level_ideal`, `measure_iff_atom` [3]
- **`MainCoitGameClosed`** Orders closed under descending sequences answer in the longer game. `ClosedDown.distrib` [3]
- **`MainCoitGameWins`** The second player wins the game of length κ⁺ iff there is such a closed system. `Wins.answers` [–]
- **`MainStageThreeEx`** For the page on stage 3: limits in structures with definable choice; different structures with a common large set. `limits_large` [–]
- **`MainStageThreeLev`** For the page on stage 3: what it needs on the levels over a measure and over the club filter. `lev_proper` [3]
- **`MainStageThreeIter`** For the page on stage 3: more on the iterate of (L_δ[V], ∈, V): increasing indices, the start, a smaller bound on θ. `iterate_small`, `iterate_delta` [3]
- **`MainStageThreeCalc`** For the page on stage 3: one list of minimal copies serves all infinite ordinals; no single map can be left out. `each_needed` [3]

### 2.23 Track A: what a common construction of the four families must keep

- **`MainTrack`** The laws for names, arrows, supports and repeated witnesses; a family that obeys them embeds in the critical names. `laws_iff` [K]
- **`MainTrackStatement`** The statement for the four families of the project. `four_common`, `four_same_iff` [K]
- **`MainTrackFamilies`** The four families, and two more, obey the laws. `idempotents_laws` [K]
- **`MainTrackTapes`** So they realize the same tapes. `idempotents_holds` [K]
- **`MainTrackTests`** Tests of the laws: too strong, too weak? `literal_fails` [K]
- **`MainTrackOrd`** The laws over all linear orders. `ordLaws_iff` [K]
- **`MainTrackOrdForms`** Which families have a form over all orders. `hasForm_iff`, `four_whole_iff` [K]
- **`MainTrackOrdTests`** Tests of the laws over all orders. `plain_words_fail` [–]
- **`MainTrackRes`** Names from patterns of resemblance of order two: relabelling never changes the value, so the laws fail for them with relabelling as arrow. `value_eq_iota` [–]
- **`MainTrackResFrame`** What is left of the laws without "every name becomes a mark", and all families that obey it with a split. `Laws.below_trans` [K]
- **`MainTrackResCore`** Over the core of these patterns no arrows that preserve R₁ have the laws; all laws but one can be had. `core_no_laws` [K]
- **`MainTrackResCommon`** What the four families and the patterns have in common. `five_laws` [–]
- **`MainTrackChain`** A chain of points in the relation R₁ below C, taken as marks. `top_le` [–]
- **`MainTrackChainTypes`** Which chains exist below C in the relations R₁ and R₂. `Along.type_lt` [–]
- **`MainTrackChainMove`** Moving the marks keeps R₁ and R₂; all laws but one hold, for this action too. `slide_rel` [–]
- **`MainTrackChainDiagram`** Finite patterns around such marks, over any linear order, and the rule that moves them. `lab_first` [–]
- **`MainTrackChainValue`** The least copies move with the rule. `least_of_marks` [–]
- **`MainTrackChainFamily`** Names with parameters over all linear orders: all laws but one. `value_map` [–]
- **`MainTrackExt`** A further law: every arrow is a least extension of its values on the marks. `Least.weaken` [–]
- **`MainTrackExtClass`** The families with well-ordered names that obey it, described completely (with one more law). `classify` [–]
- **`MainTrackExtFive`** The four families and the patterns obey the new laws. `three_new` [–]
- **`MainTrackExtOrd`** A map between two families over ℕ extends in one way to all linear orders. `OrdFamily.Whole.spread` [–]

### 2.24 The completion test of the roadmap

When a level of the programme counts as finished, as one definition for any calculus of patterns, and which levels meet it. Cites most: 2.21, 2.22.

- **`MainBenchDef`** Definitions: the five parts of the test, and the second score. `agree_self` [F 2b]
- **`MainBenchZero`** Stage 0 (patterns of order two) passes. `zero_passes` [F]
- **`MainBenchOrder`** The order calculus of one measure passes. `order_passes` [F]
- **`MainBenchMove`** Patterns with one moving map fail the first score; along ω they meet the second. `oneMover_not_least` [F]
- **`MainBenchMixed`** Mixed tapes: the parts that are proved. `charts_occ` [2b]
- **`MainBenchOcc`** Recognition of Mixed tapes is computable; under total F it is decidable which of them occur among the dyadic charts. `mixedOcc` [2b]
- **`MainBenchOccTab`** Laver tables and the test of a chart are computable. `value_computable` [–]
- **`MainBenchOccFront`** Under total F the list of the minimal charts of a tape is computable. `front_computable` [–]
- **`MainBenchSum`** Order and addition of one measure as a level: it fails the first score and has the second along ω. `sums_not_least` [–]
- **`MainBenchSumRec`** The facts of this level do not recover the shifts. `raiseP_facts` [–]
- **`MainBenchSumLang`** Levels whose patterns speak a finite language; the test alone lets levels of constants pass, and so does this condition. `Level.OfLang.few_copies` [–]
- **`MainBenchGuard`** For each part of the test an artificial calculus that fails it. `point_passes` [–]
- **`MainBench`** All these results in one table. `benchmark` [F]

### 2.25 The command-line tool

Cites most: 2.9, 2.10, 2.15, 2.16.

- **`Tool`** Questions about a tape with proved answers. `answer_means` [M W A J R]
- **`ToolTerm`** Typed terms for ranks, for reading and writing. `okD_iff` [M W A J R]
- **`ToolRun`** Calls, sequence and run of a tape. `memberF_spec` [–]
- **`ToolMore`** All questions of the tool with their proved answers. `answer_means` [–]
- **`ToolWide`** The classes `OrdW` and `OrdA` in the tool. `WT.made` [–]
- **`ToolMain`** Reading the input and printing; no theorems. [–]

## 3. What no main result uses

**Whole modules.** 199 of the 825 modules (42629 of 233763 lines) are used by none of the main results; 57 of them are used by the collections. Counted by theorems: 9460 of 15890 theorems lie under a main result, 10668 with the collections. The rest is not waste: a theorem can be a result of its own.

**Not used does not mean that it can go**: 108 of the 199 are still imported, directly or through others, by the files of the main results.

The column "what it seems to be" is a **guess** for the user to decide; nothing was deleted or moved.

| What it seems to be | Modules (lines) | Why |
|---|---|---|
| Superseded, by the guess | `PositionLed`° (138), `Locate`° (115), `Plan`° (141), `Compile`° (108), `CompileRank`° (99), `Band`° (91), `Indices`° (112) | the first compiler, for position-led expressions only; `AllMixed` does all Mixed tapes |
| Superseded, by the guess | `Composite` (101), `CompositeCanonical` (112), `AssemblyRules` (126), `AssemblySeeds` (127), `AssemblyDomain` (143) | the translator by a search; `ComposeRName` recurses on the tape. `AssemblyDomain` defines the class `CompositeInput`, which other modules still cite |
| Superseded, by the guess | `WalkAll`° (164), `WalkName`° (187), `WalkNameQ`° (107), `ComposeREntry`° (50), `JointWide`° (216), `SymJoint`° (247), `GenGap`° (82), `GenJoint`° (226), `MixJoint`° (239) | entry points of earlier rounds; `TreeJoint`, then `LeafJoin` and `OpsNames` do more |
| Superseded, by the guess | `LeafNamed`° (60), `WqoPick`° (342) | earlier forms: `LeafCls` and `LeafJoin` for the first two, `WqoMkt` for the third |
| Superseded, by the guess | `WalkNormal` (202) | one name for each ordinal; `OpsUnique` does this for the canonical names |
| Superseded, by the guess | `OpsTab`° (289) | a reader with a table for the product blocks; nothing cites it now |
| Side result, worth keeping | `Embedding` (110), `Canonical` (105), `LeastRoot` (112), `LeastName` (129), `Relocate` (136), `CalcCore`° (100), `CalcLevel`° (188), `WalkHalt`° (290) | facts of the first rounds on ranks and names: least and canonical names, and that the navigator stops |
| Side result, worth keeping | `CutCriterion`° (107), `MinimalLimit`° (111), `BlindObstruction`° (94), `BlindLimit`° (104), `LocalEquivalence`° (125), `LocalComplete`° (134), `LocalSound`° (126) | what a limit rule can and cannot be; bears on the open question |
| Side result, worth keeping | `IncReader`° (54), `IncIndex` (296), `LimitMember` (50), `LimitForm`° (47), `Limit` (227), `IncSplit`° (65), `IncStem`° (210), `WalkParse`° (157) | laws and forms of limit tapes beyond the recursive class |
| Side result, worth keeping | `BasesTimes` (507) | names at bases beyond the epsilon step |
| Side result, worth keeping | `BasesTameCount`° (200), `GenExact`° (207), `GenIff`° (80), `SameDrop` (223), `SameBack`° (213), `SameExp`° (234), `SamePlan`° (276), `SameLex`° (188), `SameRank`° (119), `SameShort`° (275), `SameTwo`° (144), `SamePlain`° (300), `PureAll`° (345), `PureFam` (524) | exact statements on the constructors and on rows to one cut |
| Side result, worth keeping | `LeafRest` (101), `FastWalk`° (511), `OpsCountOnce` (64), `OpsCountLoose` (190), `OpsCountNine`° (88), `OpsCountFive` (1219), `OpsCountNf`° (263) | lengths of chains, cost of the navigator, tapes with few rows, rule 5 and normal terms in the wider classes |
| Side result, worth keeping | `OpsClosed` (145), `OpsPartTape`° (160), `OpsInv`° (166) | arithmetic on tapes and natural sums (`OpsArith` for `OrdZ` is a case of `OpsClosed` for `OrdP`) |
| Side result, worth keeping | `OpsLogRun`° (259), `OpsIndex` (531), `OpsSlow` (342) | how long tapes run, and the comparison with the functions of mathlib |
| Side result, worth keeping | `BasesLeast`° (573), `BasesHydra`° (362), `BasesCopy`° (405), `BasesCopyList`° (313), `BasesCutB`° (282), `WqoPlay`° (148) | several tapes with one counter |
| Side result, worth keeping | `UniqStay`° (449), `UniqPat`° (618), `UniqLit`° (267), `UniqFlat`° (283), `UniqCalls` (1202) | shorter tapes outside the class, and bounds |
| Side result, worth keeping | `WqoTape` (242), `WqoFine` (179), `WqoForce`° (156), `WqoVanti`° (271), `WqoVpre`° (69), `WqoVrow`° (574), `WqoZlow`° (156), `OpsNestCov`° (123), `OpsHighOrd`° (160), `OpsHighRel`° (131) | coverings: finer orders, antichains, comparisons between them |
| Side result, worth keeping | `WqoXleast` (306), `WqoEwide`° (202), `WqoEgap`° (36), `WqoFprog`° (117), `WqoFzeta` (254), `WqoFwalk` (321), `WqoFseg` (428), `PlainLevels`° (93) | ranks and sequences of the wider classes and at epsilon numbers |
| Side result, worth keeping | `MainCoitTwoSum`° (407), `MainCoitPartTotal`° (217), `MainTrackRes`° (223), `MainTrackResCommon`° (117), `MainTrackChain`° (601), `MainTrackChainDiagram`° (462), `MainTrackChainMove`° (313), `MainTrackChainTypes`° (260), `MainTrackChainFamily`° (366), `MainTrackChainValue`° (250), `MainTrackExt`° (328), `MainTrackExtClass`° (381), `MainTrackExtFive`° (106), `MainTrackExtOrd`° (369), `MainMeasMovDeg`° (265), `MainMeasExpLow`° (281), `MainMeasExpPress`° (347), `MainMeasExpPow`° (291), `MainMeasExpAgree`° (380), `MainMeasExpClo`° (450), `MainMeasExpComp`° (455), `MainMeasExpProg`° (473), `MainCoitGameWins`° (153), `MainCoitInnNormal`° (100), `MainCoitLevMeasure`° (165) | results on Track A, on patterns with moving maps and on iterates that the roadmap does not name |
| Side result, worth keeping | `MainStageThreeEx`° (137) | smaller results that the page on stage 3 cites (`lanes/main/stage-3/EXPOSITION.md`) |
| Side result, worth keeping | `MainBenchOccFront`° (181), `MainBenchOccTab`° (178), `MainBenchSum`° (189), `MainBenchSumLang`° (274), `MainBenchSumRec`° (94) | the completion test for Mixed tapes and for order with addition, and what the test misses |
| Test or example | `AnyEx`° (57), `HighEx`° (58), `NestEx`° (42), `OverEx`° (54), `DeepEx`° (50), `PtrEx`° (42), `MixEx`° (64), `SameEx`° (60) | examples: these rows lie in the recursive class, checked by the kernel |
| Test or example | `PureEx`° (114) | an example for the constructor `ptr`, which others can replace |
| Test or example | `ComposeRCompare`° (36), `ComposeRRun`° (35), `DigitsRun`° (76), `BasesPowerRun`° (141), `LeafEx`° (61), `LeafLong`° (90), `WalkRun` (337), `WalkExec` (191), `WalkNormalRun` (86), `WalkAllRun`° (107), `WalkLimitRun`° (118), `WalkNameQRun`° (79), `WalkParseRun`° (118), `WalkNameRun`° (104) | programs evaluated by the kernel on raw tapes |
| Test or example | `OpsEx`° (92), `OpsSlowEx` (108), `WqoEx`° (131), `WqoTapeEx`° (85), `WqoNormalEx`° (67), `WqoReadEx`° (65), `WqoClassEx`° (51), `WqoWex`° (81), `WqoFex` (87), `MainCoitTwoExamples`° (143), `MainTrackOrdTests`° (116), `PlainWit` (131), `PlainWitLimit` (145), `PlainWitRun` (36), `PlainWitSlow` (73), `PlainWitOld` (108) | examples and tests that hypotheses can hold, or that a statement cannot be sharpened |
| Test or example | `MainBenchGuard`° (375) | artificial calculi that fail one part of the completion test each |
| Part of the command-line tool | `FastUse`° (62), `ToolWide`° (344), `ToolMain`° (790), `ToolMore`° (168), `ToolRun`° (451), `WqoMkw` (693), `WqoMk2` (508) | programs behind the command-line tool, with proofs |
| Collection | `Main`° (28), `MainClass` (161), `MainNames` (70), `MainMore` (219), `MainOrder` (118), `WqoOpen` (167), `MainStage`° (15), `MainStage0` (451), `MainStageThree` (202), `MainStage2b` (412), `MainStage2c` (305), `MainStageMeasure` (197), `MainStageRank` (289), `MainStageAlgebra` (319), `MainStageNotes` (254), `OpsFacts` (84) | restate theorems of other modules; nothing should use them |

° also not used by the collections.

**Larger parts of modules that are used.** At least 8 theorems, and at most a quarter of them under a main result: often the main result uses only a definition or one lemma.

| Module | Theorems | Under a main result | With the collections | Lines |
|---|---|---|---|---|
| `OpsCountClosed` | 62 | 6 | 49 | 1002 |
| `WqoMono` | 57 | 2 | 52 | 863 |
| `LimitTwin` | 34 | 2 | 9 | 750 |
| `UniqOut` | 61 | 2 | 2 | 747 |
| `IncWord` | 45 | 10 | 10 | 696 |
| `WalkParseComplete` | 38 | 1 | 1 | 686 |
| `UniqTwice` | 39 | 1 | 16 | 676 |
| `IncAll` | 22 | 4 | 4 | 642 |
| `LimitClose` | 24 | 5 | 10 | 576 |
| `MainCoitSigLadder` | 32 | 6 | 6 | 574 |
| `Inc` | 24 | 4 | 4 | 563 |
| `MainTrackResFrame` | 29 | 3 | 3 | 548 |
| `IncEps` | 30 | 3 | 4 | 533 |
| `WqoMkt` | 31 | 5 | 8 | 515 |
| `BasesName` | 28 | 2 | 23 | 508 |
| `MainTrackResCore` | 35 | 7 | 7 | 493 |
| `Mixed` | 35 | 7 | 7 | 488 |
| `PureHole` | 30 | 5 | 5 | 454 |
| `WqoEterm` | 29 | 5 | 5 | 448 |
| `IncJunk` | 26 | 2 | 2 | 434 |
| `WqoEdesc` | 36 | 3 | 3 | 433 |
| `IncSame` | 29 | 3 | 4 | 432 |
| `BasesExt` | 23 | 2 | 14 | 410 |
| `MainMeasMovOrd` | 20 | 5 | 5 | 409 |
| `MainCoitTwoIterate` | 30 | 1 | 1 | 407 |
| `LeafIn` | 23 | 3 | 3 | 404 |
| `OpsNoteRun` | 33 | 2 | 25 | 403 |
| `PureWord` | 15 | 2 | 2 | 392 |
| `PtrRead` | 20 | 2 | 2 | 377 |
| `FastAll` | 31 | 3 | 31 | 367 |
| `LimitIter` | 20 | 3 | 10 | 361 |
| `IncFixed` | 16 | 2 | 2 | 356 |
| `MainTrackTests` | 19 | 1 | 1 | 335 |
| `MainCoitPartExamples` | 10 | 2 | 2 | 324 |
| `WalkLimit` | 12 | 1 | 1 | 314 |
| `MainCoitLitClub` | 14 | 2 | 2 | 314 |
| `OpsCoef` | 26 | 3 | 3 | 313 |
| `IncInner` | 16 | 3 | 5 | 298 |
| `MainStageThreeLev` | 16 | 2 | 2 | 289 |
| `SymName` | 16 | 1 | 1 | 281 |
| `MainMeasCanon` | 16 | 2 | 2 | 278 |
| `WalkTrans` | 17 | 3 | 7 | 276 |
| `TreeOrd` | 10 | 1 | 1 | 274 |
| `OpsCountForm` | 12 | 2 | 2 | 255 |
| `MainTrackTapes` | 17 | 2 | 2 | 248 |
| `IncStep` | 18 | 3 | 5 | 245 |
| `WalkImage` | 30 | 0 | 0 | 242 |
| `Walk` | 22 | 2 | 3 | 235 |
| `OpsCountStay` | 15 | 1 | 9 | 234 |
| `SameOrder` | 12 | 0 | 4 | 233 |
| `WqoEex` | 22 | 0 | 6 | 233 |
| `PlainAnswers` | 21 | 1 | 1 | 232 |
| `LimitMissed` | 17 | 1 | 1 | 219 |
| `WqoVboth` | 14 | 3 | 3 | 217 |
| `MainCoitTwoParam` | 19 | 2 | 2 | 212 |
| `LimitLetter` | 9 | 1 | 1 | 209 |
| `LeafChain` | 18 | 3 | 3 | 207 |
| `IncOmega` | 21 | 3 | 3 | 202 |
| `LimitExpr` | 11 | 2 | 2 | 197 |
| `WqoXout` | 26 | 0 | 0 | 194 |
| `WriteTape` | 10 | 1 | 1 | 188 |
| `MainBenchMixed` | 14 | 0 | 0 | 188 |
| `OpsSlowName` | 25 | 2 | 2 | 176 |
| `UniqRead` | 11 | 1 | 1 | 174 |
| `LimitShapes` | 9 | 1 | 5 | 155 |
| `RecipeSearch` | 9 | 0 | 6 | 155 |
| `OpsNamTape` | 29 | 1 | 1 | 143 |
| `OpsNew` | 13 | 1 | 1 | 140 |
| `SymCode` | 9 | 1 | 1 | 135 |
| `Total` | 8 | 0 | 7 | 125 |
| `WqoEcut` | 13 | 1 | 1 | 124 |
| `TreeJoint` | 8 | 2 | 2 | 121 |
| `PureIff` | 12 | 0 | 0 | 121 |
| `OpsPlace` | 14 | 2 | 2 | 115 |
| `OpsCoefFun` | 10 | 2 | 2 | 115 |
| `WqoAns` | 9 | 2 | 5 | 105 |
| `TreeEx` | 8 | 0 | 0 | 67 |

## 4. Imports that are not needed

The modules have 1389 imports. 258 are repeated: another import of the same module brings them anyway, so they cost nothing. 50 are not used: the module compiles the same constants from its other imports (the files `Main`, `MainStage` and `MainBench`, which mostly import, are not counted). The ten that bring the most with them:

| Module | Import that it does not need | Modules no longer loaded for it | of them in the project |
|---|---|---|---|
| `WqoGapCode` | `WqoGapSeq` | 2602 | 1 |
| `OpsHighTree` | `OpsLiftMain` | 158 | 158 |
| `OpsCall` | `OpsFundEx` | 147 | 147 |
| `OpsNote` | `Tool` | 89 | 89 |
| `PlainArithTerm` | `PlainMoreProof` | 82 | 82 |
| `OpsStretch` | `OpsUpper` | 52 | 52 |
| `ComposeRTerm` | `WalkNameQ` | 43 | 43 |
| `MainCoitPartGap` | `Mathlib.SetTheory.Cardinal.Regular` | 40 | 0 |
| `PureRows` | `PureTree` | 18 | 18 |
| `WqoMark` | `PureLow` | 16 | 16 |

Each of the ten was compiled once without the import, without an error. Nothing was changed: later modules may get something through these imports, so a change needs a build of all that rests on them.

## 5. The other modules, all tracks

Sections 1 to 4 describe the modules `RoadCrossRoot…` of 23 December, 15:30. This section lists the 1456 other modules `Road*.lean`, one line each: the title in the head of the file and the first theorem or definition named there. It is made by `lanes/main/agents-2026-12-23/last-build/scratch/modules.py`; what rests on these modules is not computed. "+" means: added after 24 December, 11:27. Whose draft or operations a module uses is said for the modules with "+", and for a few others, where the head of the file or a note says it; some modules of the last part, from before 22 December, may be by other agents. For what is by Gemini or Dot among the *imports*, see the heads of the root files `RoadRoot*.lean`; these build whole tracks, `RoadRootRest` the modules outside the five tracks, and are not listed here.

### 5.1 CROSS-ROOT without one measure and Track A (69)

- **`BackBlocks`** + Blocks that go back over a call by rule 5. `BlkX.block`
- **`BackBlocksCls`** + The class `OrdB`, with blocks that go back over rule 5. `inB_halts`
- **`BackBlocksNames`** + Names for the blocks that go back over rule 5. `nameF`
- **`CallsOnly`** + What a program can find from the calls alone. `no_program`
- **`CallsOnlyTapes`** + From the calls alone, for the names of tapes. `no_names`
- **`EpsLow`** + A table of blocks for the epsilon numbers below ζ₀. `zetaTab_all` *(on a draft by Gemini; blocks by Dot)*
- **`EpsLowNames`** + The table below ζ₀ is computable; what the joined table gives. `zetaTab_computable`
- **`EpsNext`** + The first epsilon number above C. `next_least`
- **`EpsTab`** + A table of blocks for the epsilon numbers from C on (the table). `aboveCoreTab_ok` *(on a draft by Gemini)*
- **`EpsTabAll`** + A table of blocks for the epsilon numbers from C on (every number is reached). `aboveCoreTab_complete` *(on a draft by Gemini)*
- **`EpsTabComp`** + The table of blocks from C on is computable. `epsTab_computable`
- **`EpsTabNames`** + What the table from C on gives for names. `tabU_spec`
- **`EpsZeta`** + A table of blocks for the epsilon numbers from ζ₀ up to ζ_ω. `zblk_rank` *(blocks built with operations by Dot)*
- **`EpsZetaNames`** + The table from ζ₀ up to ζ_ω is computable; the joined table. `zetaOmTab_spec`
- **`Jump`** + All epsilon steps on names, from starting tapes. `jump_of_starts`
- **`JumpChain`** + Starting tapes for index runs, from C on. `spine_above`
- **`JumpLow`** + Starting tapes for index runs, below φ(ω,φ(ω,0)). `spine_below`
- **`LeastFour`** + The ranks of the valid tapes with at most four rows; 5 is the least number of rows for ε₀. `four_ranks`
- **`LeastFourTri`** + A class of tapes with rows of five entries, all with a rank. `Tri.ranked`
- **`LimitEntries`** + The entries of limit tapes that leave the class, and the class `OrdJ`. `farP_shape`
- **`LimitEntriesCalls`** + Which calls stay in the class `OrdE`. `OrdJ.toE`
- **`LimitEntriesNames`** + Names for blocks with ε-jumps. `end_eq`
- **`MainOrdParCopy`** Minimal solutions over fixed seeds are minimal copies.
- **`MainOrdParDef`** Systems with parameters. `pullN`
- **`MainOrdParMain`** Systems with parameters: solvability does not depend on them. `solvP_iff`
- **`MainOrdParPress`** Pressing exponents with fixed points.
- **`MainOrdSysBridge`** The bridge: names are ordinals, with their own order, + and ·ω^(ω^j). `cmp_ord`
- **`MainOrdSysCopy`** Systems are patterns.
- **`MainOrdSysDef`** Finite systems of facts about unknown ordinals.
- **`MainOrdSysDefin`** x·ω^(ω^j) is definable from + alone.
- **`MainOrdSysMain`** The minimal solutions of a system, listed. `minSol_iff`
- **`MainOrdSysPress`** Finitely many exponents pressed below ω^(J+1).
- **`MainOrdSysProg`** The programs, and how good the bound is. `sols_primrec`
- **`MainOrdSysPull`** A solvable system has a solution below ω^(ω^(J+1)).
- **`MainStageThreeGame`** The filter game: easy cases, and what the one strategy says. `one_step`
- **`MainStageThreePat`** Stage 3: what decomposed patterns keep. `copies_iff`
- **`NamesCtoA`** + From names for `OrdC` to names for `OrdA`. `namesC_iff_mul_pow`
- **`NamesCtoAWide`** + Names for `OrdC` give names for `OrdA`. `namesA_iff_namesC`
- **`NamesMore`** + Names under operations: the general theorem. `OpOk.cls`
- **`NamesMoreB`** + From names for `OrdC` to names for `OrdB`, and for every class that is built in the same way. `namesB_iff_namesC`
- **`NamesMoreMain`** + What the main question asks beyond the classes. `names_iff_finds`
- **`NamesOrdE`** + Names for the class `OrdE`. `ordE_iff`
- **`NamesOrdEJump`** + The epsilon steps on names. `ordJ_iff`
- **`NamesOrdELaw`** + Closed forms for the closing rows after words of steps. `cap_law`
- **`NamesPhiOm`** + The table below φ(ω,0) and the class `OrdA`. `namesA_of_phiOm_gap`
- **`OrdETest`** + A test for the blocks with closing rows after words of steps. `tst_in`
- **`OrdETestComp`** + The test for `OrdE` as one partial recursive function. `ordE_test`
- **`OrdETestOut`** + Tapes outside `OrdE`. `outT_spec`
- **`OutsideFour`** + Words of steps after any block, and their closing rows. `Law.cap`
- **`SevenRows`** + The tape with seven rows outside `OrdA` has a name, and why it is outside. `seven_name`
- **`StandIns`** + Tapes with idle rows have the ranks of tapes without them, 1: the laws. `Weak.mul`
- **`StandInsIdle`** + Tapes with idle rows have the ranks of tapes without them, 2: idle rows. `WStep.close`
- **`StandInsList`** + Tapes with idle rows have the ranks of tapes without them, 3: sixteen tapes with seven rows. `same_rank`
- **`StandInsSquare`** + Rows that square a factor, and closing rows over them. `Mult`
- **`TailClass`** + Tails of rows (h,j,·,·)/1, 2: the class `OrdG`. `St.good`
- **`TailComp`** + Tails of rows (h,j,·,·)/1, 4: the test for `OrdG` as one partial recursive function. `ordG_test`
- **`TailFinds`** + Tails of rows (h,j,·,·)/1, 5: from a tape of `OrdG` a tape of `OrdE` of the same rank, by one program. `finds_ordG`
- **`TailLaws`** + Tails of rows (h,j,·,·)/1 and closing rows, 1: the laws. `idle_tail`
- **`TailOrder`** + Tails of rows (h,j,·,·)/1, 6: the order for `OrdG`. `orderG`
- **`TailSeven`** + Tails of rows (h,j,·,·)/1, 7: tapes with four and with seven rows. `seven_in`
- **`TailTest`** + Tails of rows (h,j,·,·)/1, 3: a test for `OrdG` that also gives the stand-in. `yes_right`
- **`ThirdCall`** + One call into the recursive class, the count. `M_grows`
- **`ThirdCallRows`** + One call into the recursive class, flat or not. `one_call`
- **`WqoEComp`** + `covE` and `covA` are partial recursive. `covE_partrec`
- **`WqoECompAgree`** + `covE` and `covA` agree on the tapes of `OrdA` that are read early. `agree`
- **`WqoECompBudget`** + One budget for each tape, and the answers of `covE` and `covA`. `budget_mattersE`
- **`WqoECompOrder`** + The orders behind `covE` and `covA` as computable functions. `c_oLp`
- **`WqoEGen`** + A well-quasi-order on terms with words, and when it is monotone for the values. `tl_wqo`
- **`WqoEOrd`** + A decidable well-quasi-order on `OrdE` (and `OrdB`), monotone for the rank. `covE_wqo`

### 5.2 One measure: iterates and levels (167)

- **`MainCoitAgreeCollapse`** Closed parts of the hierarchy and their collapse. `small_number`
- **`MainCoitAgreeDiag`** The measure of a stage is not in a later stage. `diag_core`
- **`MainCoitAgreeFix`** The embedding into the iterate, and ordinals that it does not move. `jp_small`
- **`MainCoitAgreeNormal`** Two normal measures on κ.
- **`MainCoitAgreeTail`** Critical points and the measures at limit stages. `iso_id`
- **`MainCoitAgreeUnique`** One measure for one κ. `measure_unique`
- **`MainCoitAleAgree`** Agreement of two structures whose maps agree, for each limit δ. `agree`
- **`MainCoitAleBase`** Relations and functions given by bounded formulas with parameters in L_δ[V], for each limit δ. `BF`
- **`MainCoitAleCert`** The truth relation of an element of L_δ[V] is in L_δ[V], for each limit δ.
- **`MainCoitAleChoice`** Choice almost everywhere, for each limit δ.
- **`MainCoitAleDiag`** The measure of a stage is not in a later stage, for each limit δ. `pred_in`
- **`MainCoitAleDir`** The iterates of (L_δ[V], ∈, V) from the functions in L_δ[V], for each limit δ.
- **`MainCoitAleImg`** Sets of levels, and transitive images of L_δ[V], for each limit δ. `image_normal`
- **`MainCoitAleIter`** Well-founded iterates are levels, for each limit δ. `iterate_map`
- **`MainCoitAleLos`** Iterates of L_δ[V] and Łoś's theorem, for each limit δ.
- **`MainCoitAleMaps`** The maps between the stages, for each limit δ. `kap_lt`
- **`MainCoitAleName`** Every element of L_d[V] is definable over L_e[V] from finitely many ordinals below d and the set of the levels.
- **`MainCoitAleOmega`** A function with values below ω is constant almost everywhere, for each limit δ.
- **`MainCoitAleRel`** The functions and relations on κ that are elements of L_δ[V], for each limit δ.
- **`MainCoitAleSeed`** Elements below the points, and traces, for each limit δ.
- **`MainCoitAleStage`** Stages of stages, for each limit δ. `iterOf_add`
- **`MainCoitAleStep`** The iterates are iterated ultrapowers, for each limit δ. `ultrapower_theta`
- **`MainCoitAleTail`** Agreement of the stages of two structures on a club, for each limit δ.
- **`MainCoitAleTheta`** Comparison of two structures L_δ[V], for each limit δ. `theta_compare`
- **`MainCoitAleTru`** Truth of a set E, with assignments of bounded rank. `exists_fr`
- **`MainCoitBndHull`** A part of L_δ[V] with κ names, and its collapse.
- **`MainCoitBndMain`** From which length on levels at κ agree with a measure. `two_below`
- **`MainCoitBndPlain`** From which length on small levels agree with a measure: plain statements. `same_length_below`
- **`MainCoitBndPlus`** The first ordinal that is not an image of κ in L[V]. `small_plus`
- **`MainCoitClaMul`** κ is closed under multiplication. `kap_closed`
- **`MainCoitClaOne`** κ + ω ≤ κ⁺ of L[V] for each infinite κ.
- **`MainCoitCldAgree`** Agreement of two structures whose maps agree, for ω·δ = δ. `agree`
- **`MainCoitCldChoice`** Choice almost everywhere, for ω·δ = δ.
- **`MainCoitCldDiag`** The measure of a stage is not in a later stage, for ω·δ = δ. `pred_in`
- **`MainCoitCldExample`** Examples: a closed δ that is not a limit of closed ordinals, and a δ that is not closed.
- **`MainCoitCldImg`** The image of L_δ[V] is a level, for ω·δ = δ. `image_normal`
- **`MainCoitCldIter`** Well-founded iterates are levels, for ω·δ = δ.
- **`MainCoitCldLos`** Iterates of L_δ[V] and Łoś's theorem, for ω·δ = δ.
- **`MainCoitCldMain`** Iterated ultrapowers of (L_δ[V], ∈, V) for closed δ. `theta_closed`
- **`MainCoitCldMaps`** The maps between the stages, for ω·δ = δ. `kap_lt`
- **`MainCoitCldMul`** If δ is closed, the image is closed.
- **`MainCoitCldName`** Every element of L_d[V] is definable from finitely many ordinals below d and the set of the levels.
- **`MainCoitCldOmega`** A function with values below ω is constant almost everywhere.
- **`MainCoitCldOrd`** Ordinals δ with ω·δ = δ, and an order of the finite sets of ordinals.
- **`MainCoitCldSeed`** Elements below the points, and traces, for ω·δ = δ.
- **`MainCoitCldStage`** Stages of stages, for ω·δ = δ. `iterOf_add`
- **`MainCoitCldStep`** The iterates are iterated ultrapowers, for ω·δ = δ. `ultrapower_theta`
- **`MainCoitCldTail`** Agreement of the stages of two structures on a club, for ω·δ = δ.
- **`MainCoitCldTheta`** Comparison of two structures L_δ[V], for ω·δ = δ. `theta_compare`
- **`MainCoitCldUnif`** One formula for all nice sets, and maps that keep bounded formulas.
- **`MainCoitCondCol`** Condensation. `condensation`
- **`MainCoitCondElem`** For which δ the maps are elementary. `low_const`
- **`MainCoitCondNum`** Subsets of a level appear before the next cardinal. `small_part`
- **`MainCoitCondRec`** One formula that recognises the levels.
- **`MainCoitCondUnif`** Łoś's theorem for all formulas: the exact condition.
- **`MainCoitCondUniq`** Uniqueness and short levels. `unique_plus`
- **`MainCoitCrdCard`** Cardinals at which Łoś's theorem fails. `aleph_fails`
- **`MainCoitCrdDiag`** Functions κ → M that are definable over M. `choose_one`
- **`MainCoitCrdElem`** No Łoś theorem, no elementary map. `cst_elem_iff`
- **`MainCoitCrdEnum`** The enumeration of a definable set of ordinals. `seg_mem`
- **`MainCoitCrdHold`** When Łoś's theorem holds at a cardinal, and the exact conditions. `reg_los`
- **`MainCoitCrdLater`** After the first step there is no definable unbounded function.
- **`MainCoitCrdRefl`** A singular cardinal δ of the same cofinality as κ where Łoś's theorem holds.
- **`MainCoitCrdStage`** After the first step all maps are elementary. `stage_height`
- **`MainCoitCrdUlt`** Truth in the first iterate, in terms of M.
- **`MainCoitCtbCol`** Condensation when κ moves. `exists_level`
- **`MainCoitCtbDef`** Definable elements. `dfS_elm`
- **`MainCoitCtbElem`** Elementary parts and uniform formulas.
- **`MainCoitCtbExample`** The example, from one hypothesis.
- **`MainCoitCtbFull`** Small levels from a normal measure on all subsets. `not_countable`
- **`MainCoitCtbIter`** Iterates of a small level. `exists_into`
- **`MainCoitCtbNorm`** Normality goes down.
- **`MainCoitCtbUnif`** Łoś's theorem for all formulas goes down. `names_theory`
- **`MainCoitCtbUniq`** Two small levels. `ptw_mem`
- **`MainCoitDirImg`** A transitive image of L_δ[V] is again a level. `image_normal`
- **`MainCoitDirIter`** A well-founded iterate of L_δ[V] is a level L_δ'[V'].
- **`MainCoitDirLos`** The iterates of (L_δ[V], ∈, V) from the functions in L_δ[V], for closed limits δ of closed ordinals.
- **`MainCoitDirName`** The function from names to sets, and choice in L_δ[V], without numbers.
- **`MainCoitDirRel`** The functions and relations on κ that are elements of L_δ[V].
- **`MainCoitDirSem`** A transitive set with truth and names for D contains L_D[V].
- **`MainCoitDirStep`** The iterates are iterated ultrapowers, δ a closed limit of closed ordinals.
- **`MainCoitDirTheta`** Comparison of two structures L_δ[V], δ a closed limit of closed ordinals. `theta_compare`
- **`MainCoitDirTruth`** Truth in the levels below D as an element of L_δ[N], without numbers.
- **`MainCoitDirUd`** Statements about a transitive set, and maps that keep bounded formulas.
- **`MainCoitDisAe`** Almost all ξ < κ are closed.
- **`MainCoitDisCtb`** Disagreement for small and for countable levels. `levels_disagree_ae`
- **`MainCoitDisFirst`** The first level at which two families differ. `first_same`
- **`MainCoitDisForm`** The traces of the levels at the ordinals below κ.
- **`MainCoitDisLev`** The level at ξ, and its uniqueness. `trace_iff`
- **`MainCoitDisMain`** Small levels disagree at almost all ξ, without an assumption on L[U]. `disagree_ae`
- **`MainCoitDisPart`** The definable part over a set of parameters, from the truth relation.
- **`MainCoitDisRank`** The rank function of a level, as a set.
- **`MainCoitDisSet`** The set of the traces.
- **`MainCoitElemCert`** "Closed limit of closed ordinals" by a certificate.
- **`MainCoitElemEnum`** Enumerations of definable classes of ordinals are elements of the levels.
- **`MainCoitElemFail`** An ample δ for which the maps are not elementary. `sent_true`
- **`MainCoitElemLos`** Łoś's theorem for all formulas. `map_elem`
- **`MainCoitElemRefl`** Reflection gives Łoś's theorem for all formulas. `refl_regular`
- **`MainCoitGapCalc`** Relations between sets that are definable in L[V]. `Ev`
- **`MainCoitGapCol`** From a good node to a small level.
- **`MainCoitGapDis`** Good nodes that disagree.
- **`MainCoitGapHul`** Hulls as a relation in L[V].
- **`MainCoitGapLen`** The exact length κ⁺ of L[V]. `long_plus`
- **`MainCoitGapMain`** A small level of length ≥ κ⁺ of L[U] that disagrees with U, in the case of countable cofinality. `gap_level`
- **`MainCoitGapPlain`** A disagreement at the length κ⁺ of L[V]: plain statements.
- **`MainCoitGapRnk`** Two recursions in L[V]. `exists_ord`
- **`MainCoitGapTree`** Good points. `Dn`
- **`MainCoitKapChain`** Well-foundedness is absolute for L_δ[V].
- **`MainCoitKapGap`** No measure between two critical points.
- **`MainCoitKapInner`** An inner sequence of names with trees is not descending.
- **`MainCoitKapLevel`** How large the outer level must be. `level_two_kappas`
- **`MainCoitKapMark`** An ordinal between two critical points as a least element.
- **`MainCoitKapName`** Each name has a tree in L_δ[V].
- **`MainCoitKapRec`** Recursion inside L_δ[V], and descending sequences.
- **`MainCoitKapSmall`** Any lengths: the subsets of κ are comparable.
- **`MainCoitKapStage`** Two structures with one measure on κ ≤ κ'. `two_kappas_explicit`
- **`MainCoitKapTree`** Names with trees of measure one.
- **`MainCoitKapWell`** The iterates of L_δ[V] are well-founded for a measure that is normal only inside.
- **`MainCoitLalBoth`** Two structures on κ ≤ κ', for all limit lengths from κ⁺ on. `level_two_plus`
- **`MainCoitLalCond`** Condensation for every limit δ.
- **`MainCoitLalFull`** One bounded formula that recognises levels, for each limit δ > ω.
- **`MainCoitLalLen`** One measure, two lengths, both limits. `kp_same`
- **`MainCoitLalNormal`** Condensation of a level with a normal measure, for each limit δ > κ.
- **`MainCoitLimAmple`** The two hierarchies have the same sets below δ exactly for ample δ. `limC_fails`
- **`MainCoitLimMeasure`** Normal measures over L_δ[V] for a closed limit δ.
- **`MainCoitLimPair`** Closed ordinals are the ordinals ω^(ω^a), and ample ordinals are the epsilon numbers.
- **`MainCoitLimSlow`** The hierarchy T is slow between closed ordinals.
- **`MainCoitLowBoth`** Two measures, κ ≤ κ', lengths from κ⁺ on. `short_fails`
- **`MainCoitLowCond`** Condensation for all δ with ω·δ = δ. `same_measure`
- **`MainCoitLowDom`** A function above all functions of a short level.
- **`MainCoitLowFirst`** The first image of κ depends on the length. `no_stage`
- **`MainCoitLowFull`** One bounded formula that recognises levels.
- **`MainCoitLowLen`** One measure, two lengths. `kp_same`
- **`MainCoitLowNormal`** Condensation of a level with a normal measure. `same_iff`
- **`MainCoitLowTwo`** Two structures on κ ≤ κ': any lengths, and lengths from κ⁺ on. `two_plus`
- **`MainCoitMixKap`** Small levels at κ that disagree with the measure. `disagree_list`
- **`MainCoitMixLev`** Small levels at almost all ξ < κ have a limit at κ.
- **`MainCoitMixLim`** The limit of the levels at ξ, for almost all ξ < κ. `press'`
- **`MainCoitMixRel`** Disagreement among the small levels that contain given large sets.
- **`MainCoitMixTwo`** Two small levels at ξ that contain a given list and disagree.
- **`MainCoitMixUp`** Properties of levels that go up along elementary maps, and three lemmas on levels.
- **`MainCoitMnyBound`** Where the disagreement is found.
- **`MainCoitMnyEnum`** The sets of rank < κ, listed inside L[V].
- **`MainCoitMnyExact`** The number is exact for families of this kind.
- **`MainCoitMnyHull`** Hulls of κ-many elements, listed inside L[V]. `hull_wit`
- **`MainCoitMnyMain`** As many small levels as κ⁺ of L[V] has elements. `disagree_card`
- **`MainCoitMnyMore`** When κ⁺ of L[V] is κ⁺, and how many there can be. `plus_full`
- **`MainCoitMnyPlain`** One measure: how many small levels at κ disagree. `DisagreeKappa`
- **`MainCoitMnyPlainProof`** The statements of `RoadCrossRootMainCoitMnyPlain` are theorems.
- **`MainCoitMnyPlus`** The ordinal κ⁺ of L[V], and the constants of the recursion. `kap_lt_plus`
- **`MainCoitMnyRec`** Recursion inside the levels.
- **`MainCoitSamDiag`** Two small levels with the same κ need not be comparable. `not_initial`
- **`MainCoitSamHull`** Small levels at almost every ordinal below κ.
- **`MainCoitSamTwo`** Two levels generated over all ordinals below κ.
- **`MainCoitSamUnif`** A level with names in which witnesses cannot be chosen.
- **`MainCoitStageAdd`** Iterating a stage further. `iterOf_add`
- **`MainCoitStageComp`** Comparison of stages. `stage_ultrapower`
- **`MainCoitStageDen`** The iterate along any order is a level: the sets of the functions. `stV`
- **`MainCoitStageMaps`** The maps between the stages. `pt_col`
- **`MainCoitStageMove`** The iterate along any order is a level: names and formulas.
- **`MainCoitStageNormal`** The image of the measure is a normal measure.
- **`MainCoitTruExample`** The whole picture for a small level. `no_map_below`
- **`MainCoitTruGen`** The least generator. `part_sub`
- **`MainCoitTruMap`** A map from ω onto κ in L_{d+2}[V]. `exists_thin`
- **`MainCoitTruPg`** Programs for formulas, with codes. `cor_iff`
- **`MainCoitTruSame`** Levels with a finite generator and the same κ. `not_shorter`
- **`MainCoitTruSet`** The truth relation of L_d[V], as a set. `truth_mem`

### 5.3 One measure: measures and their names (98)

- **`MainMeasAbsRank`** Functions for ranks above the successor cardinal of `#Ω`. `Canon.add`
- **`MainMeasAbsRefl`** One name for all measures above `W`: it reflects to the segments, and so it can fail. `Absolute.reflect`
- **`MainMeasAbsSet`** One name for all measures above `W`: what a set can do, and what is needed. `one_set`
- **`MainMeasBothBench`** Closed patterns with movers pass the whole benchmark test. `closed_primrec`
- **`MainMeasBothFill`** Every copy of a pattern with movers lies in a copy of a closed one.
- **`MainMeasBothGap`** Patterns with movers whose least copy is forced. `gap_ge`
- **`MainMeasBothPat`** Patterns with order, sums and moving maps. `gen_copy`
- **`MainMeasClaxDef`** Conditions for the patterns of closed sets. `last_glue`
- **`MainMeasClaxReal`** A structure that satisfies the conditions is a closed set. `nu`
- **`MainMeasClosDef`** Closed finite sets of points. `Cl`
- **`MainMeasClosPat`** The patterns of closed sets. `typ_unique`
- **`MainMeasColGreedy`** Names of greedy copies. `greedy_least`
- **`MainMeasColGrid`** Limit ordinals and points: names in closed form.
- **`MainMeasColIter`** Limit ordinals and points in the iterates.
- **`MainMeasColLevel`** The level of the iterates with order, limits and points. `kmap`
- **`MainMeasColMain`** Order, limits and points in the iterates of one measure: the results.
- **`MainMeasColName`** Names in closed form; the condition on the sets.
- **`MainMeasColRec`** Which facts are missing for recovery. `kmap_sc`
- **`MainMeasColSet`** A set that is harmless without the points. `shift_lev`
- **`MainMeasFinColl`** Taking one power out of all exponents.
- **`MainMeasFinCopy`** The patterns with products and their translation have the same least copies.
- **`MainMeasFinEx`** Examples for the patterns with finitely many relations.
- **`MainMeasFinGap`** Finite sets of ordinals with similar gaps. `Near.block`
- **`MainMeasFinMul`** The club filter decides the relations of order, addition and multiplication. `mulDecided`
- **`MainMeasFinName`** Names in the iterates of order, addition and multiplication. `uniform`
- **`MainMeasFinNeed`** What the new relations mean, and that they are needed. `mark_iff`
- **`MainMeasFinPat`** Finitely many relations: products with a point as the second factor.
- **`MainMeasFinProg`** The conditions for a pattern and the translation are programs.
- **`MainMeasFrlDef`** Closed sets with free letters. `Cl.cf`
- **`MainMeasFrlGreedy`** The first choice of exponents.
- **`MainMeasFrlLeast`** Without a sign for ω there are no least copies. `no_least`
- **`MainMeasFrlMaps`** The maps that carry copies to copies, without the relation "closed letter". `move_exists`
- **`MainMeasFrlPat`** Patterns with free letters, their copies and their least copies. `LF`
- **`MainMeasFrlProg`** The programs for the patterns with free letters.
- **`MainMeasFrlRel`** Relations, tests on names, and the exponent of a letter.
- **`MainMeasFrlRep`** The patterns represent the finite closed sets with free letters. `copF_closed`
- **`MainMeasInCol`** Sums over coloured indecomposable elements. `sums_rule`
- **`MainMeasInGrid`** Names of indecomposable elements.
- **`MainMeasInIter`** Addition inside the iterates.
- **`MainMeasInLev`** The level of the iterates with order, sums, indecomposable elements and points. `sum_least`
- **`MainMeasInLow`** Patterns without points do not see the iteration. `sum_plus`
- **`MainMeasInMul`** Multiplication by ω from the left.
- **`MainMeasInOm`** x ↦ ω·x in the iterates.
- **`MainMeasInPat`** Patterns with order, sums, indecomposable points and points.
- **`MainMeasInRec`** Recovery for the calculus with sums and points. `kom_carries`
- **`MainMeasInSet`** Addition below κ is a set of L_δ[V].
- **`MainMeasInSum`** Decomposed patterns in ordered sums. `isum_lt_iff`
- **`MainMeasInSys`** Two systems.
- **`MainMeasInX`** A set from L_δ[V] together with addition and the points. `x_grid`
- **`MainMeasLabMin`** Minimal copies of arbitrary patterns in the finite language. `press`
- **`MainMeasLabProg`** A program for the minimal copies of arbitrary patterns in the finite language. `TstY`
- **`MainMeasLabWorld`** Minimal copies along other well-orders. `low_inf`
- **`MainMeasMemFree`** Patterns without quantifiers: which diagrams occur. `dia_iff`
- **`MainMeasMemIter`** Patterns without quantifiers in the iterates. `free_transfer`
- **`MainMeasMemRep`** Computable functions in bounded formulas about sets.
- **`MainMeasMemSet`** Order with a set in the iterates. `iter_occ`
- **`MainMeasMemUndec`** Patterns with bounded facts: occurrence and comparison are undecidable. `undecidable`
- **`MainMeasMemWord`** Order with finitely many sets: coloured words. `words_occ`
- **`MainMeasNfEx`** Examples for the direct program.
- **`MainMeasNfForm`** Finite orders, normal patterns, and the comparison in all worlds. `finite_sharp`
- **`MainMeasNfName`** Names of exponents, and sums of seeds as patterns of sums. `od`
- **`MainMeasNfOrd`** Systems of conditions on exponents: the greedy solution. `grd_sol`
- **`MainMeasNfProg`** A direct program for the least copy of a decomposed pattern.
- **`MainMeasNfRight`** The direct program is right. `cand_right`
- **`MainMeasOtName`** The order of the names of the calculus with order, sums and marks. `cmp_nor`
- **`MainMeasOtPow`** ω^A for a linear order A, on lists. `Pw.map`
- **`MainMeasOtProg`** Embeddings between N(X) and powers of ω over X, by programs on lists. `down`
- **`MainMeasPclDef`** Closed finite sets of points for order, sums and products. `hull`
- **`MainMeasPclName`** Normal names of points of the iterates of (order, +, ·). `ptx_nx`
- **`MainMeasPclPat`** The patterns of closed sets for order, sums and products. `read`
- **`MainMeasPclProg`** The programs for the patterns of closed sets.
- **`MainMeasPclRel`** The seven relations on names, and moving the closed letters. `tsx_G`
- **`MainMeasPclRep`** The patterns represent the finite closed sets. `copy_closed`
- **`MainMeasPrdCmp`** Order, addition and multiplication: a program that compares, adds and multiplies names. `addx`
- **`MainMeasPrdCopy`** Copies of the patterns, and their least copies. `pair`
- **`MainMeasPrdDbl`** A function of ordinals that keeps order and products, but not sums.
- **`MainMeasPrdEx`** Least copies: when the pointwise minimum is a copy.
- **`MainMeasPrdFact`** The relations of the points, on names. `indA_iff`
- **`MainMeasPrdFour`** Four relations are enough for recovery.
- **`MainMeasPrdMin`** The numbers of the marks in a minimal copy. `first`
- **`MainMeasPrdNeed`** None of the four relations can be left out.
- **`MainMeasPrdPat`** Patterns with order, sums, products and powers by marks. `wrd`
- **`MainMeasPrdProg`** The patterns, their translation and their least copies are primitive recursive.
- **`MainMeasPrdRec`** Which maps carry copies to copies. `ren_lt`
- **`MainMeasPrdTerm`** Taking one of the first letters out.
- **`MainMeasPrdTr`** The letters of a copy are a copy of the translation. `to_tr`
- **`MainMeasSdsGreedy`** The first choice of exponents, with new beginnings. `greedy'`
- **`MainMeasSdsPat`** Patterns with "same seed", their copies and their least copies. `read_copy`
- **`MainMeasSdsProg`** The programs for the patterns with "same seed".
- **`MainMeasSdsRel`** "The same seed" on points. `sm_let`
- **`MainMeasSdsRep`** Least copies, occurrence and representation, with "same seed". `names_copyS`
- **`MainMeasSheDef`** Existential formulas in the iterates of (order, addition). `gapF`
- **`MainMeasStrCopy`** The copies of a pattern of a closed set, along an arbitrary linear order. `eq_all`
- **`MainMeasStrName`** The level of closed sets over the names alone. `Nor.add`
- **`MainMeasStrSeq`** Descending sequences of copies. `tup_pat`
- **`MainMeasStrVal`** The first elements of a well-order, as one sequence. `rng_wf`
- **`MainMeasTermIter`** Moving indices up, for the iterates of a measure with a predicate. `inner_choice`
- **`MainMeasTermShift`** Moving indices up moves the points up. `no_drop`

### 5.4 One measure: patterns and the completion test (105)

- **`MainBenchBysIts`** What the points of the iterates can say. `red`
- **`MainBenchBysMap`** Reflection by maps between iterates. `rfHier`
- **`MainBenchBysRefl`** The reflection relations of stage 0 do not break up into sizes of steps. `row_one_not_steps`
- **`MainBenchBysSee`** Where the measure is seen on the points, and where not. `pt_mem_cst`
- **`MainBenchBysTest`** Which relations between ordinals factor through sizes of steps?. `Steps.first`
- **`MainBenchCfxBoth`** The level of the sets that are closed in both ways. `mrb_few`
- **`MainBenchCfxCeil`** What order and moving maps can see at most. `ceiling_scales`
- **`MainBenchCfxDef`** The second closure for moving maps: the points that are fixed with y. `clF_hull`
- **`MainBenchCfxMin`** Minimal copies. `clF_min`
- **`MainBenchCfxNo`** No least copies for the second closure.
- **`MainBenchClaxDef`** The patterns of closed sets, given by a list of conditions. `wkl_not`
- **`MainBenchClosDef`** The level of closed sets. `clos_common`
- **`MainBenchClosSub`** What closed sets say about their subsets. `clos_sub`
- **`MainBenchContDef`** Conditions against names as patterns. `names_out`
- **`MainBenchContExp`** Constants in the level of decomposed names. `const_named`
- **`MainBenchContMov`** What `closedMovers` says along ω. `closed_om`
- **`MainBenchContStage`** The structures of the game meet the hypotheses of the agreement theorems.
- **`MainBenchContTab`** Which known levels meet the conditions B and F. `closedMovers_not_types`
- **`MainBenchCttDef`** Do the maps of a level carry information of their own?. `News.own`
- **`MainBenchCttNamed`** The two conditions for levels with a named map. `still`
- **`MainBenchCttTab`** The two conditions on the levels of movers.
- **`MainBenchCttTrick`** A level without content that meets every condition. `blk_passes`
- **`MainBenchCttZero`** The two conditions for stage 0. `zero_none`
- **`MainBenchElfBase`** Sums of powers, for the step from exponents to points. `ClA`
- **`MainBenchElfCal`** Calculi of finite closed sets of ordinals with a ceiling. `Cal.passes`
- **`MainBenchElfCmp`** The step against the known levels.
- **`MainBenchElfCst`** A calculus of closed sets with constants. `any_ceiling`
- **`MainBenchElfIter`** Iterating the step: hereditary Cantor normal forms. `tower_ceiling`
- **`MainBenchElfLift`** The step from exponents to points. `lift_closed`
- **`MainBenchElfSuc`** Order with marks for successors and limits.
- **`MainBenchEnxCeil`** Representation, and the new ceiling. `min_partsN`
- **`MainBenchEnxDef`** A closure from moving maps that sees the next exponent.
- **`MainBenchEnxLevel`** The level of the closed sets with the next exponent. `enx_few`
- **`MainBenchEnxNum`** Exponents ω·a + b. `exists_replaceN`
- **`MainBenchEnxPat`** Patterns with marks for the next exponent, and their least copies. `embN_iff`
- **`MainBenchExpDef`** Decomposed patterns with addition and the maps x ↦ x·ω^(ω^j) pass the test. `decomp_passes`
- **`MainBenchExpLang`** Decomposed patterns with a bound for the numbers j.
- **`MainBenchFinConst`** Points without a seed are constants of the finite language.
- **`MainBenchFinDef`** A level of a finite language with order, addition and products that passes the test.
- **`MainBenchForgetDef`** Forgetting names: a level with names over a raw level. `Refines.front_passes`
- **`MainBenchForgetExp`** Forgetting names, for one measure. `allx_refines`
- **`MainBenchForgetIff`** Forgetting names: how much the theorem says, and which parts pass. `Refines.more`
- **`MainBenchFrlDef`** The level of closed sets with free letters. `frl_recover`
- **`MainBenchFrlRaw`** The patterns without a sign for ω: no least copies, but the second score.
- **`MainBenchFrlSub`** What the patterns with free letters say, and what they do not. `frl_seed_copy`
- **`MainBenchLabDef`** The finite language with all patterns. `lab_occ`
- **`MainBenchLabName`** From decomposed patterns to all patterns. `built_nt`
- **`MainBenchMfrCut`** Every copy of a pattern with movers lies above a small one. `keep`
- **`MainBenchMfrEx`** The minimal copies change with the ordinal.
- **`MainBenchMfrFront`** Patterns with moving maps have the second score along every infinite ordinal. `movers_front_all`
- **`MainBenchMfrProg`** The minimal copies along every ordinal, by one program. `cop_iff`
- **`MainBenchMmpAct`** How the named maps act. `act_least`
- **`MainBenchMmpIter`** The calculus `mrp` along the iterates of one measure. `stage_points`
- **`MainBenchMmpMap`** Patterns that contain maps.
- **`MainBenchMmpProg`** A program for the minimal copies of a diagram of points and maps.
- **`MainBenchMmsHul`** Which finite sets have a finite closed superset.
- **`MainBenchMmsMap`** How far a point can go with maps that respect ω·ξ. `bld`
- **`MainBenchMmsNo`** Stops made with the maps that respect ω·ξ: no finite hulls. `fixed_mem`
- **`MainBenchMmsRep`** The new closed sets and the calculus `rep S`, S = ω·ξ.
- **`MainBenchMrpDef`** Moving maps along a well-order: two relations and a closure that are defined from the maps. `cl_tuple`
- **`MainBenchMrpLevel`** The level of the finite closed sets for moving maps. `mrp_rep`
- **`MainBenchMrpOld`** The intended structure, and the older level of closed patterns with movers.
- **`MainBenchMrpPat`** The calculus of finite closed structures, by laws. `laws_real`
- **`MainBenchMrpSub`** What restriction to finite sets of points and maps preserves. `emb_moves`
- **`MainBenchNitBase`** Four facts about the level with one named map. `famF`
- **`MainBenchNitLev`** A named map along the iterates of one level. `aleIts`
- **`MainBenchNitSys`** A named map along iterates: what holds for every system of iterates. `takes_iff`
- **`MainBenchNitTwo`** A named map along the iterates of two levels. `two_theta`
- **`MainBenchNmvExt`** What the named map says, closed sets, and a map without least copies.
- **`MainBenchNmvIff`** Comparison needs a computable rule. `nmv_compare_iff`
- **`MainBenchNmvInf`** Systems with infinite exponents. `solo_least`
- **`MainBenchNmvLevel`** Levels with one named map for all worlds. `fam_agree_iff`
- **`MainBenchNmvLift`** Movers given by a rule on exponents. `mv_add`
- **`MainBenchNmvRed`** Copies as solutions.
- **`MainBenchNmvRule`** The movers with a rule on exponents. `nmv_agree`
- **`MainBenchNmvSys`** Systems of exponents. `sol_least`
- **`MainBenchNrpAdd`** Programs for the closed sets, and ξ ↦ β + ξ for every β. `prog_uniform`
- **`MainBenchNrpDef`** The representation theorem for one named map. `clS_up`
- **`MainBenchNrpExt`** What the closure contains, the embeddings, and limits. `clS_floor_add`
- **`MainBenchNrpGen`** The level `rep S`: restriction to arbitrary finite observations, and what S adds.
- **`MainBenchNrpMin`** Least copies of closed sets, and restriction to finitely many points. `Val`
- **`MainBenchNrpMul`** The closed sets of ξ ↦ ω·ξ. `mul_passes`
- **`MainBenchNstCopy`** What the copies for ξ ↦ β + ξ and ξ ↦ ω·ξ show. `add_type`
- **`MainBenchNstMap`** One named map on names over an arbitrary linear order, and two well-orders. `shift_ini`
- **`MainBenchPclDef`** The level of closed sets with order, sums and products. `pcl_common`
- **`MainBenchPclSub`** What the patterns of closed sets with products say, and what they do not. `pcl_free`
- **`MainBenchPrdConst`** What the level `prd` does not show. `prd_const`
- **`MainBenchPrdDef`** A level with order, addition and multiplication that passes the test. `prd_passes`
- **`MainBenchRpcAbs`** Closed sets are the sets in which nothing changes its meaning. `abs_iff`
- **`MainBenchRpcDet`** With a named map: is a closed tuple determined?. `Named`
- **`MainBenchRpcIts`** The patterns of closed sets along iterates. `above_below`
- **`MainBenchRpcMov`** The first point that x cannot reach, with maps that respect S. `emb_all`
- **`MainBenchRpcTwo`** A second closure.
- **`MainBenchRpcTyp`** What the embeddings can do with a tuple, and its type. `cut_largest`
- **`MainBenchSdsDef`** The level of closed sets with free letters and "same seed". `sds_count`
- **`MainBenchSdsSub`** What "same seed" adds, and what it does not. `same_new`
- **`MainBenchSheArith`** Arithmetic inside the iterates. `df_plus`
- **`MainBenchSheDef`** What the patterns of closed sets decide. `ex_mono`
- **`MainBenchSheFull`** All first-order formulas: what one point can store. `code`
- **`MainBenchStrCore`** The arithmetical cores of the level of closed sets.
- **`MainBenchStrTab`** Which parts of the level hold for which orders. `every_order`
- **`MainBenchUipDir`** A partition property of ordinals with sums and products, proved from Cantor normal forms.
- **`MainBenchUipLev`** The partition property of the points, proved with the calculus of closed sets.
- **`MainBenchUipNo`** Without the products the partition property fails.
- **`MainBenchUipRam`** Ramsey's theorem for finite tuples of natural numbers.

### 5.5 Statements from plain definitions (35)

- **`MainPlainAle`** One measure: iterates of L_δ[V] for every limit δ, as statements from the same plain definitions. `LimitIteratesExist`
- **`MainPlainAleProof`** The statements of `RoadCrossRootMainPlainAle` are theorems.
- **`MainPlainCla`** One measure: the form of κ, and short levels, as statements from the same plain definitions. `KappaForm`
- **`MainPlainClaProof`** The statements of `RoadCrossRootMainPlainCla` are theorems.
- **`MainPlainDis`** One measure: small levels need not agree. `AgreeFromPlus`
- **`MainPlainDisProof`** The statements of `RoadCrossRootMainPlainDis` are theorems.
- **`MainPlainIdx`** One measure: maps of the index order, critical points, well-foundedness, from plain definitions. `IndexMaps`
- **`MainPlainIdxLevel`** Maps, critical points and formulas for the iterates of the library.
- **`MainPlainIdxLimit`** Iterates along finite orders give iterates along all orders.
- **`MainPlainIdxMap`** Maps of the index order, for every structure S₀.
- **`MainPlainIdxProof`** The statements of `RoadCrossRootMainPlainIdx` for levels are theorems.
- **`MainPlainIter`** One measure: iterated ultrapowers along every linear order, from plain definitions.
- **`MainPlainIterLevel`** The iterates of the library are iterates by the plain definition. `dsys_at`
- **`MainPlainIterProof`** The statements of `RoadCrossRootMainPlainIter` are theorems.
- **`MainPlainIterUnique`** Uniqueness of iterates along every linear order.
- **`MainPlainJ`** The levels J_α[V] and measurable cardinals: definitions and statements. `Rud`
- **`MainPlainJCert`** Certificates for the values of terms.
- **`MainPlainJForm`** Formulas as terms. `fd_sub`
- **`MainPlainJJump`** One step of the levels J, and why ω·δ = δ is needed. `BZ.sub`
- **`MainPlainJLev`** J_δ[V] = L_δ[V] if ω·δ = δ.
- **`MainPlainJMeas`** Normal measures on all subsets and measurable cardinals.
- **`MainPlainJRec`** Recursion inside a hierarchy. `Good`
- **`MainPlainJTerm`** Terms for the rudimentary functions. `fr_trans`
- **`MainPlainJThm`** Uniqueness from κ⁺ and condensation for the levels J.
- **`MainPlainLal`** One measure: parts of a level, and two critical points, for every limit δ, as statements from the same plain definitions. `LimitCondensation`
- **`MainPlainLalProof`** The statements of `RoadCrossRootMainPlainLal` are theorems.
- **`MainPlainLong`** Well-founded iterates from κ⁺ of L[V] on. `wf_long`
- **`MainPlainMeas`** One measure: the main theorems as statements, from plain definitions. `Fml`
- **`MainPlainMeasBase`** The plain definitions agree with those of the library. `L_eq`
- **`MainPlainMeasProof`** The statements of `RoadCrossRootMainPlainMeas` are theorems.
- **`MainPlainMix`** One measure: small levels at κ itself, and the measure. `DisagreeAt`
- **`MainPlainMixProof`** The statements of `RoadCrossRootMainPlainMix` are theorems.
- **`MainPlainMore`** One measure: further theorems as statements, from the same plain definitions. `NormalUp`
- **`MainPlainMoreBase`** Bridges for `RoadCrossRootMainPlainMore`. `bd_to`
- **`MainPlainMoreProof`** The statements of `RoadCrossRootMainPlainMore` are theorems.

### 5.6 Track A (14)

- **`MainTrackPair`** How the two points of an R₂-pair can move. `lower_moves`
- **`MainTrackPairBlock`** Moving a block up, with a wall that reaches only to the end of the block.
- **`MainTrackPairStay`** An action that moves only the upper points of R₂-pairs.
- **`MainTrackTorFamily`** The family over all linear orders from the tower rule. `towerOrd_frame`
- **`MainTrackTorFind`** The diagram of a name that moves, without search.
- **`MainTrackTorLocate`** A program that finds the diagram of a name. `codeOf`
- **`MainTrackTorNames`** Names over all linear orders from the tower rule. `Site.one`
- **`MainTrackTorValue`** The plan read off a pattern gives the name.
- **`MainTrackTwo`** Moving a block up, for both relations. `move_iff`
- **`MainTrackTwoMove`** Actions on patterns that move pairs in the relation R₂. `every_moves`
- **`MainTrackTwrAction`** The values of the diagrams: the rule gives the towered action.
- **`MainTrackTwrHeight`** Patterns without long chains of R₂ below the end of a chain. `low_iff`
- **`MainTrackTwrProgram`** A program for the rule. `run_read`
- **`MainTrackTwrRule`** The rule on finite diagrams for the towered action. `Tower.map_id`

### 5.7 RCA₀ and stronger theories (WEAK BASE) (695)

- **`RoadWeakBaseBasOrd`** Tapes over any base step, part 3: the order of the canonical tapes, in every model of RCA₀. `tp_lin`
- **`RoadWeakBaseBasRead`** Tapes over any base step, part 2: unique reading over the step S, in every model of RCA₀. `unique_reading`
- **`RoadWeakBaseBasRow`** Tapes over any base step, part 1: the rows of a source, in every model of RCA₀. `prt_eps`
- **`RoadWeakBaseBatBnd`** Tapes over any base step, part 4: a reader, and the set of the canonical tapes, in every model of RCA₀. `can_le`
- **`RoadWeakBaseBatOrd`** Tapes over any base step without a condition on the rows, part 3: the order of the canonical tapes, in every model of RCA₀. `tp_lin`
- **`RoadWeakBaseBatRead`** Tapes over any base step without a condition on the rows, part 2: unique reading, in every model of RCA₀. `nb_all`
- **`RoadWeakBaseBatRow`** Tapes over any base step without a condition on the rows, part 1: the rows of a source, in every model of RCA₀. `gt_Tb`
- **`RoadWeakBaseBatSen`** Tapes over any base step, part 5: one sentence for every base step. `stpLinSent`
- **`RoadWeakBaseBatStd`** Tapes over any base step, part 6: the base steps of the library, on ℕ. `RR_stB`
- **`RoadWeakBaseChain`** The frame of the finite proof in every model of RCA₀. `descends`
- **`RoadWeakBaseClnNat`** On the usual numbers `ResC m` is the theorem on the finite list of types. `srv_true`
- **`RoadWeakBaseClnOrd`** The level of closed sets: one finite list of types for every property given by types. `clos_list`
- **`RoadWeakBaseClosCopy`** Copies of closed tuples of names, in every model of RCA₀. `Same`
- **`RoadWeakBaseClosFirst`** The first m elements of a well-order, for each m and as one function. `ca_of_first`
- **`RoadWeakBaseClosLeast`** Least copies of closed patterns in every model of RCA₀. `least_seeds`
- **`RoadWeakBaseClosMain`** One function to all least copies is ACA₀, in every model of RCA₀. `ClosFun`
- **`RoadWeakBaseClosName`** The order of the names over a linear order of a model. `LexS`
- **`RoadWeakBaseClosRec`** Recursion, ACA₀, well-orders in every model of RCA₀. `rec_fun`
- **`RoadWeakBaseClosRen`** A copy is determined by its seeds and marks, in every model of RCA₀. `copy_ren`
- **`RoadWeakBaseClosSeq`** Finite sequences in every model of RCA₀. `exists_seq`
- **`RoadWeakBaseClosStd`** In the model ℕ the coded names are the names.
- **`RoadWeakBaseClosTrue`** In the model ℕ the coded level is the level of closed sets.
- **`RoadWeakBaseClrAny`** Patterns that are not closed: what needs ACA₀, in every model of RCA₀. `any_iff`
- **`RoadWeakBaseClrBlk`** One term less often, in nonincreasing lists. `del_lt`
- **`RoadWeakBaseClrDio`** Smaller numbers with the same sums and the same order, in every model of RCA₀. `shrink_num`
- **`RoadWeakBaseClrHul`** The closed set of short names is small, in every model of RCA₀. `hull_of`
- **`RoadWeakBaseClrMin`** Minimal copies of patterns that are not closed, in every model of RCA₀. `min_ex`
- **`RoadWeakBaseClrOrd`** The order of the names by recursion on the linear order, in every model of RCA₀. `ord_succ`
- **`RoadWeakBaseClrRed`** Short lists with the same order and the same sums, in every model of RCA₀. `red_ex`
- **`RoadWeakBaseClrSee`** The copy with given seeds, in every model of RCA₀. `seed_least`
- **`RoadWeakBaseClrSen`** Given seeds, patterns that are not closed, and the order of the names, as one sentence derivable in RCA₀. `rest_prv`
- **`RoadWeakBaseClrSho`** Short names with the same relations, in every model of RCA₀. `short_ex`
- **`RoadWeakBaseCltAx`** The list of conditions for closed sets, in every model of RCA₀.
- **`RoadWeakBaseCltCmp`** One comparison for all orders, in every model of RCA₀. `cmp_names`
- **`RoadWeakBaseCltDat`** Patterns as finite data, in every model of RCA₀. `Axm`
- **`RoadWeakBaseCltGood`** Good orders, no least element, and the rest of the agreement on ℕ. `good_iff_least`
- **`RoadWeakBaseCltHull`** Every finite set of names lies in a closed one, in every model of RCA₀. `sort_ex`
- **`RoadWeakBaseCltLaw`** The laws of sums and products of names, in every model of RCA₀.
- **`RoadWeakBaseCltMin`** Minimal elements of sets of copies, and BΣ⁰₂. `min_iff`
- **`RoadWeakBaseCltMore`** Two additions on closed sets in models of RCA₀. `ca_iff_closD`
- **`RoadWeakBaseCltOcc`** Uniqueness and occurrence of patterns, in every model of RCA₀. `iso_names`
- **`RoadWeakBaseCltOrd`** "N(X) is a well-order for every well-order X" is ACA₀, in every model of RCA₀. `wo_iff`
- **`RoadWeakBaseCltReal`** Every structure that satisfies the list is realized, in every model of RCA₀. `Mu`
- **`RoadWeakBaseCltRec`** The shifts are recovered, in every model of RCA₀. `rec_names`
- **`RoadWeakBaseCltTrue`** In the model ℕ the formalized level is the known one. `copD_true`
- **`RoadWeakBaseCovLowExp`** + A well-order below the covering, part 4: the expressions below φ(ω,0) as exponents, in every model of RCA₀. `Re_refl`
- **`RoadWeakBaseCovLowLab`** + A well-order below the covering, part 3: exponents for the terms over o, p and v_m, in every model of RCA₀. `ta_refl`
- **`RoadWeakBaseCovLowMap`** + A well-order below the covering, part 5: the map from M_ℓ to the terms, and covcSent ⟹ mlSent over RCA₀. `exk_nn`
- **`RoadWeakBaseCovLowSrc`** + A well-order below the covering, part 2: a symbol κ_b for each label b, and canonical sources, in every model of RCA₀. `ts_kap`
- **`RoadWeakBaseCovLowSysDef`** + The well-order for the covering of the canonical codes, part 1: the system M_ℓ, in every model of RCA₀. `Mls`
- **`RoadWeakBaseCovLowSysEnd`** + The well-order for the covering of the canonical codes, part 3: the end of the proof, for any map that reflects. `ml_of_good`
- **`RoadWeakBaseCovLowSysSen`** + The well-order for the covering of the canonical codes, part 2: the laws of M_ℓ, and the sentence. `mo_ml`
- **`RoadWeakBaseCovLowWord`** + A well-order below the covering, part 1: exponents as trees, and how their words are read, in every model of RCA₀. `rdg_lab`
- **`RoadWeakBaseCovOrdMap`** + The well-order that belongs to the covering, part 2: from notations over M to canonical codes, in every model of RCA₀. `KK_refl`
- **`RoadWeakBaseCovOrdNot`** + The well-order that belongs to the covering, part 1: nested Cantor normal forms over the system M and one point above it, in every model of RCA₀. `nfw_lin`
- **`RoadWeakBaseCovOrdSen`** + The well-order that belongs to the covering, part 3: the sentences, derivations in RCA₀, and the separation from one hypothesis. `covc_mnext_prv`
- **`RoadWeakBaseCovUpBoxDef`** + The well-order for the covering, upper side: names with boxes, their values, and the quotients. `nc`
- **`RoadWeakBaseCovUpBoxKeep`** + The well-order for the covering, upper side: the quotient W/t loses no term in which t is not embedded. `keep5`
- **`RoadWeakBaseCovUpBoxMl`** + The well-order for the covering, upper side: the values of the good names are in M_ℓ. `ml_V`
- **`RoadWeakBaseCovUpBoxOk`** + The well-order for the covering, upper side: the sets of labels in W/t, and the name of all terms. `ok_qq`
- **`RoadWeakBaseCovUpBoxTerm`** + The well-order for the covering, upper side: the terms as trees, and Lemma 1. `emb_Kl`
- **`RoadWeakBaseCovUpBoxTop`** + The well-order for the covering, upper side: the first step. `nm_first`
- **`RoadWeakBaseCovUpDown`** + The well-order for the covering of the canonical codes, upper side, part 6: the quotient goes down. `quo_lt`
- **`RoadWeakBaseCovUpEnd`** + The well-order for the covering of the canonical codes, upper side: the end, from an abstract system of names. `covc_of_sys`
- **`RoadWeakBaseCovUpEndCn`** + The well-order for the covering of the canonical codes, upper side: Lemma 6 for the terms c and n. `down_c`
- **`RoadWeakBaseCovUpEndDn`** + The well-order for the covering of the canonical codes, upper side: Lemma 6 in the kinds 0 and 1. `nx_new`
- **`RoadWeakBaseCovUpEndFin`** + The well-order for the covering of the canonical codes: both directions over RCA₀. `ml_covc`
- **`RoadWeakBaseCovUpEndHit`** + The well-order for the covering of the canonical codes, upper side: the replaced box, and the name N. `hit_ex`
- **`RoadWeakBaseCovUpEndK2`** + The well-order for the covering of the canonical codes, upper side: Lemma 6 in kind 2, and for all terms. `down2`
- **`RoadWeakBaseCovUpEndNm`** + The well-order for the covering of the canonical codes, upper side: the good names, and the bounds for their members. `Iv`
- **`RoadWeakBaseCovUpEndSep`** + Separations above the covering of the canonical codes, without a hypothesis. `full_covc'`
- **`RoadWeakBaseCovUpEndSum`** + The well-order for the covering of the canonical codes, upper side: sums with many equal members. `insB_lt`
- **`RoadWeakBaseCovUpEndVal`** + The well-order for the covering of the canonical codes, upper side: the three kinds of values, and how they go down. `V0_lt`
- **`RoadWeakBaseCovUpGood`** + The well-order for the covering of the canonical codes, upper side, part 9: the quotient of a good name is good. `gd_quo`
- **`RoadWeakBaseCovUpKeep`** + The well-order for the covering of the canonical codes, upper side, part 10: nothing is lost. `quo_keep`
- **`RoadWeakBaseCovUpLab`** + The well-order for the covering, upper side: the labels as the trees of the ranking. `emb_of_lt`
- **`RoadWeakBaseCovUpMem`** + The well-order for the covering of the canonical codes, upper side, part 7: the clauses of membership and quotient.
- **`RoadWeakBaseCovUpName`** + The well-order for the covering of the canonical codes, upper side, part 2: names for sets of labels, and their values. `ml_v`
- **`RoadWeakBaseCovUpOrd`** + The well-order for the covering of the canonical codes, upper side, part 1: expressions of stage 0. `sub_lt`
- **`RoadWeakBaseCovUpQuo`** + The well-order for the covering of the canonical codes, upper side, part 5: membership and quotient. `lab_zero`
- **`RoadWeakBaseCovUpRel`** + The well-order for the covering of the canonical codes, upper side, part 8: comparison of words, good names.
- **`RoadWeakBaseCovUpStep`** + The well-order for the covering of the canonical codes, upper side, part 3: each step on the names goes down. `W_new`
- **`RoadWeakBaseCovUpSys`** + The well-order for the covering, upper side: the system of names, but for Lemma 6. `upSys`
- **`RoadWeakBaseCovUpTmCan`** + The well-order for the covering, upper side: the terms behind canonical tapes, part 2: the canonical sources. `cp_can`
- **`RoadWeakBaseCovUpTmEnd`** + The well-order for the covering, upper side: from good pairs of terms to good pairs of canonical codes. `covc_of_cp`
- **`RoadWeakBaseCovUpTmRead`** + The well-order for the covering, upper side: the terms behind canonical tapes, part 1: the reading. `Cp`
- **`RoadWeakBaseCovUpTree`** + The well-order for the covering of the canonical codes, upper side, part 4: label trees, their order, words. `lt_iff`
- **`RoadWeakBaseCvbCov`** Covering over any base step, part 2: covering, the order, good pairs, in every model of RCA₀. `cvr_tap`
- **`RoadWeakBaseCvbSen`** Covering over any base step, part 3: one sentence for every base step. `stpTreeSent`
- **`RoadWeakBaseCvbTree`** Covering over any base step, part 1: the rows determine the tree, and equal rows do not depend on the step, in every model of RCA₀. `tree_rows`
- **`RoadWeakBaseDrvCmp`** The completeness theorem for derivations in second-order arithmetic. `complete`
- **`RoadWeakBaseDrvDef`** Derivations in second-order arithmetic, and soundness. `Drv.sound`
- **`RoadWeakBaseDrvRca`** Derivability in RCA₀. `rca_prv`
- **`RoadWeakBaseExactAca`** + The exact strength, part 7: the system S₀, S with induction only for formulas without quantifiers over sets. `der_ax₀`
- **`RoadWeakBaseExactAcaRfn`** + The exact strength, part 8: the scheme for the theory without induction for all formulas. `TP₀.tp`
- **`RoadWeakBaseExactDec`** + The exact strength, part 1: canonical codes and their order by bounded formulas. `pCod`
- **`RoadWeakBaseExactInd`** + The exact strength, part 6: from transfinite induction to "no sequence of codes below c descends", inside S. `prog_seq`
- **`RoadWeakBaseExactMain`** + The exact strength, part 3: the finite statement follows from the truth of derivable ∃-sentences. `psi_prv`
- **`RoadWeakBaseExactRfn`** + The exact strength, part 5: the scheme. `rfn_fnd`
- **`RoadWeakBaseExactSen`** + The exact strength, part 4: the system S with "the codes below c are a well-order" for each code c, and the sentence. `tp_ext`
- **`RoadWeakBaseExactTree`** + The exact strength, part 2: the tree of the finite descents. `ub_ex`
- **`RoadWeakBaseExprCod`** + The well-order of the canonical codes, said for expressions. `nd_ne_iff_prv`
- **`RoadWeakBaseExprCodStd`** + What `neSent` says in ℕ. `cmp_ord`
- **`RoadWeakBaseExprCodType`** + The order type of the expressions. `expr_type`
- **`RoadWeakBaseFinBound`** Finite objects: the recursion of the parser (section 3, item 5 of the paper proof), its form and its bounds. `rec_fuel`
- **`RoadWeakBaseFinCanon`** Finite objects: the canonical source, in every model of RCA₀ (section 2, "Tidy, print", first part). `rec_stage`
- **`RoadWeakBaseFinCanonStd`** Finite objects: on ℕ the coded canonical source is the one of the chain. `can_std`
- **`RoadWeakBaseFinChain`** The principle KT(Σ) excludes descending sequences of sources, in every model of RCA₀ (section 10 of the paper proof). `no_descent_src`
- **`RoadWeakBaseFinCmp`** Finite objects: the comparator in every model of RCA₀.
- **`RoadWeakBaseFinCodHt`** + The finite form for canonical codes: heights of the names, and the sizes of their values. `qs_v`
- **`RoadWeakBaseFinCodLab`** + The finite form for canonical codes: the height of a quotient of a set of labels. `hv_quo`
- **`RoadWeakBaseFinCodLow`** + The finite form of covering for canonical codes implies the finite form for descents in M_ℓ. `rows_fk`
- **`RoadWeakBaseFinCodMain`** + The finite form of covering for canonical codes is the finite form for descents in M_ℓ, and the finite ladder. `flc_iff_sml`
- **`RoadWeakBaseFinCodPi2`** + The finite forms for terms and for canonical codes as sentences ∀k ∃w θ with bounded θ. `flcPi2`
- **`RoadWeakBaseFinCodQuo`** + The finite form for canonical codes: the height of a quotient of a name. `hw_qq`
- **`RoadWeakBaseFinCodSen`** + The finite form of covering for canonical codes, as a sentence without a set variable. `Flc`
- **`RoadWeakBaseFinCodUp`** + The finite form for descents in M_ℓ implies the finite form of covering for canonical codes. `good_of_sml`
- **`RoadWeakBaseFinCover`** Finite objects: an embedding of the trees does not lower the value, in every model of RCA₀ (section 7 of the paper proof). `sr_sh`
- **`RoadWeakBaseFinGamCod`** + Transfinite induction along the system M_ℓ with heights in M_Γ: codes of formulas.
- **`RoadWeakBaseFinGamCode`** + Transfinite induction along the system M_ℓ with heights in M_Γ: sizes of codes.
- **`RoadWeakBaseFinGamCon`** + From the finite form for descents in M_Γ to the finite form of covering for recognized tapes, with a hypothesis on names. `flm_of_sys`
- **`RoadWeakBaseFinGamDesc`** + Transfinite induction along the system M_ℓ with heights in M_Γ: the sizes of the heights, in every model of RCA₀. `Smg`
- **`RoadWeakBaseFinGamDrv`** + Transfinite induction along the system M_ℓ with heights in M_Γ: derivations as codes.
- **`RoadWeakBaseFinGamDv`** + Transfinite induction along the system M_ℓ with heights in M_Γ: rules for the derivations.
- **`RoadWeakBaseFinGamEmb`** + Transfinite induction along the system M_ℓ with heights in M_Γ: S is a part.
- **`RoadWeakBaseFinGamEnd`** + The finite form for M_Γ: from a bound for the heights of the names to `SzSys`. `szSys`
- **`RoadWeakBaseFinGamFlm`** + The finite form of covering for recognized tapes is the finite form for descents in M_Γ. `flm_iff_smg`
- **`RoadWeakBaseFinGamFml`** + Transfinite induction along the system M_ℓ with heights in M_Γ: formulas.
- **`RoadWeakBaseFinGamHt`** + The finite form for M_Γ: heights of the names.
- **`RoadWeakBaseFinGamHtQ`** + The finite form for M_Γ: the height of a quotient of a name. `hw_qq`
- **`RoadWeakBaseFinGamHtVal`** + The finite form for M_Γ: the values of the names have at most 2^(4h + 7) symbols. `qs_vl`
- **`RoadWeakBaseFinGamMain`** + The finite form for descents in M_Γ, and what it gives for the finite form of covering of recognized tapes. `smgSent`
- **`RoadWeakBaseFinGamNd`** + Transfinite induction along the system M_ℓ with heights in M_Γ: the rule. `ti_all`
- **`RoadWeakBaseFinGamPath`** + Transfinite induction along the system M_ℓ with heights in M_Γ: the reduction along false formulas.
- **`RoadWeakBaseFinGamRed`** + Transfinite induction along the system M_ℓ with heights in M_Γ: the reduction.
- **`RoadWeakBaseFinGamRows`** + The term of a recognized tape is not much larger than the tape, in every model of RCA₀. `vz_rd`
- **`RoadWeakBaseFinGamSize`** + The terms of M_Γ in `Nt`: how many rows their tapes have. `wt_Qg`
- **`RoadWeakBaseFinGamSum`** + Heights in the system M_Γ, with a point above the system M_ℓ, in every model of RCA₀. `kLt_cod`
- **`RoadWeakBaseFinGamTre`** + Transfinite induction along the system M_ℓ with heights in M_Γ: the trees.
- **`RoadWeakBaseFinGamTree`** + Transfinite induction along the system M_ℓ with heights in M_Γ: the weights of the trees.
- **`RoadWeakBaseFinGamTrm`** + Transfinite induction along the system M_ℓ with heights in M_Γ: terms.
- **`RoadWeakBaseFinGamUp`** + By the finite form for descents in M_Γ, S with transfinite induction along the system M_ℓ derives no contradiction. `dv_sep`
- **`RoadWeakBaseFinGamVal`** + Transfinite induction along the system M_ℓ with heights in M_Γ: sets of false formulas.
- **`RoadWeakBaseFinGamWide`** + The finite form for descents in M_Γ with a much larger bound for the sizes, in every model of RCA₀. `wide`
- **`RoadWeakBaseFinLin`** Finite objects: the canonical form keeps the value, and the order of the codes is linear, in every model of RCA₀ (sections 8 and 9 of the paper proof). `rea_eq`
- **`RoadWeakBaseFinLinStd`** Finite objects: the theorem in the model ℕ is the statement of the chain.
- **`RoadWeakBaseFinNmLab`** + The finite form for M_Γ: the heights of the sets of labels in a quotient. `hc_quo`
- **`RoadWeakBaseFinNota`** Finite objects: the notations below ε₀ in every model of RCA₀ (section 4 of the paper proof). `ad`
- **`RoadWeakBaseFinOrd`** Finite objects: the comparator is a total preorder, in every model of RCA₀ (L1). `cE_T3`
- **`RoadWeakBaseFinRec`** Finite objects: recursion on codes in every model of RCA₀. `rec_size`
- **`RoadWeakBaseFinScript`** Finite objects: lists, sums and scripts in every model of RCA₀ (sections 2 and 3 of the paper proof). `rec_one`
- **`RoadWeakBaseFinSepCod`** + Transfinite induction along all canonical codes with heights in M: codes of formulas.
- **`RoadWeakBaseFinSepCode`** + Transfinite induction along all canonical codes with heights in M: sizes of codes.
- **`RoadWeakBaseFinSepDesc`** + Transfinite induction along all canonical codes with heights in M: the sizes of the heights, in every model of RCA₀. `lz_vs`
- **`RoadWeakBaseFinSepDrv`** + Transfinite induction along all canonical codes with heights in M: derivations as codes.
- **`RoadWeakBaseFinSepDv`** + Transfinite induction along all canonical codes with heights in M: rules for the derivations.
- **`RoadWeakBaseFinSepEmb`** + Transfinite induction along all canonical codes with heights in M: S is a part.
- **`RoadWeakBaseFinSepFml`** + Transfinite induction along all canonical codes with heights in M: formulas.
- **`RoadWeakBaseFinSepMain`** + The finite forms of the two cases of Kruskal's theorem are different over ACA₀. `fouSent`
- **`RoadWeakBaseFinSepNd`** + The rule of transfinite induction along all canonical codes, in the calculus with the point above them. `ti_all`
- **`RoadWeakBaseFinSepPath`** + Transfinite induction along all canonical codes with heights in M: the reduction along false formulas.
- **`RoadWeakBaseFinSepRed`** + Transfinite induction along all canonical codes with heights in M: the reduction.
- **`RoadWeakBaseFinSepSum`** + Heights in the system M, with a point above all canonical codes, in every model of RCA₀. `kLt_cod`
- **`RoadWeakBaseFinSepTre`** + Transfinite induction along all canonical codes with heights in M: the trees.
- **`RoadWeakBaseFinSepTree`** + Transfinite induction along all canonical codes with heights in M: the weights of the trees.
- **`RoadWeakBaseFinSepTrm`** + Transfinite induction along all canonical codes with heights in M: terms.
- **`RoadWeakBaseFinSepUp`** + By the finite form of Kruskal's theorem for terms over c, g, h, f, S with transfinite induction along ALL canonical codes derives no contradiction. `dv_sep`
- **`RoadWeakBaseFinSepVal`** + Transfinite induction along all canonical codes with heights in M: sets of false formulas.
- **`RoadWeakBaseFinSource`** Finite objects: sources, their expressions and trees, in every model of RCA₀ (sections 2 and 3 of the paper proof).
- **`RoadWeakBaseFinSourceStd`** Finite objects: on ℕ the coded functions on notations, scripts and sources are those of the chain. `cp_std`
- **`RoadWeakBaseFinStd`** Finite objects: on ℕ the coded comparator is the comparator of the chain.
- **`RoadWeakBaseFinSum`** Finite objects: the operations on sums in every model of RCA₀ (section 6 of the paper proof).
- **`RoadWeakBaseFinTapCod`** + Transfinite induction along the system M with heights in M_ℓ: codes of formulas.
- **`RoadWeakBaseFinTapCode`** + Transfinite induction along the system M with heights in M_ℓ: sizes of codes.
- **`RoadWeakBaseFinTapDesc`** + Transfinite induction along the system M with heights in M_ℓ: the sizes of the heights, in every model of RCA₀. `qs_le`
- **`RoadWeakBaseFinTapDrv`** + Transfinite induction along the system M with heights in M_ℓ: derivations as codes.
- **`RoadWeakBaseFinTapDv`** + Transfinite induction along the system M with heights in M_ℓ: rules for the derivations.
- **`RoadWeakBaseFinTapEmb`** + Transfinite induction along the system M with heights in M_ℓ: S is a part.
- **`RoadWeakBaseFinTapFml`** + Transfinite induction along the system M with heights in M_ℓ: formulas.
- **`RoadWeakBaseFinTapMain`** + The finite form for descents in M_ℓ, and what it gives for the finite form of covering. `smlSent`
- **`RoadWeakBaseFinTapMap`** + The finite form of covering for recognized tapes implies the finite form of Kruskal's theorem for the terms over c, g, h, f. `rows_le`
- **`RoadWeakBaseFinTapNd`** + Transfinite induction along the system M with heights in M_ℓ: the rule. `ti_all`
- **`RoadWeakBaseFinTapPad`** + The finite form of covering for recognized tapes: any terms in `Nt` with at most 2^(k^(i+1)) rows. `pad_slow`
- **`RoadWeakBaseFinTapPath`** + Transfinite induction along the system M with heights in M_ℓ: the reduction along false formulas.
- **`RoadWeakBaseFinTapQn`** + From the system M_ℓ to the terms in `Nt`, in every model of RCA₀. `nv_refl`
- **`RoadWeakBaseFinTapRed`** + Transfinite induction along the system M with heights in M_ℓ: the reduction.
- **`RoadWeakBaseFinTapSep`** + The finite form of covering for recognized tapes is not derivable from the finite forms for terms without h and for descents of canonical codes. `tape_chain`
- **`RoadWeakBaseFinTapSize`** + The terms of M_ℓ in `Nt`: how many rows their tapes have. `rows_nt`
- **`RoadWeakBaseFinTapSum`** + Heights in the system M_ℓ, with a point above the system M, in every model of RCA₀. `kLt_cod`
- **`RoadWeakBaseFinTapTre`** + Transfinite induction along the system M with heights in M_ℓ: the trees.
- **`RoadWeakBaseFinTapTree`** + Transfinite induction along the system M with heights in M_ℓ: the weights of the trees.
- **`RoadWeakBaseFinTapTrm`** + Transfinite induction along the system M with heights in M_ℓ: terms.
- **`RoadWeakBaseFinTapUp`** + By the finite form for descents in M_ℓ, S with transfinite induction along the system M derives no contradiction. `dv_sep`
- **`RoadWeakBaseFinTapVal`** + Transfinite induction along the system M with heights in M_ℓ: sets of false formulas.
- **`RoadWeakBaseFinTidy`** Finite objects: tidy keeps the value, and equivalent tidy expressions are equal, in every model of RCA₀ (sections 8a and 9 of the paper proof). `tid_eq`
- **`RoadWeakBaseFinTree`** Finite objects: trees as codes, the embedding relation, KT(Σ).
- **`RoadWeakBaseFiniteEqArith`** + The finite forms for terms and for canonical codes, part 6: canonical codes and their order without a set variable. `dCodA`
- **`RoadWeakBaseFiniteEqMain`** + The finite forms for terms and for canonical codes, part 5: the equivalence in every model of RCA₀. `fnd_of_ftm`
- **`RoadWeakBaseFiniteEqName`** + The finite forms for terms and for canonical codes, part 4: the size of the values of names. `nw_quo`
- **`RoadWeakBaseFiniteEqRows`** + The finite forms for terms and for canonical codes, part 2: the number of rows of an expression. `leng_ro`
- **`RoadWeakBaseFiniteEqSen`** + The finite forms for terms and for canonical codes, part 7: the sentences. `fndSent`
- **`RoadWeakBaseFiniteEqSize`** + The finite forms for terms and for canonical codes, part 3: rows of an expression against symbols of its term. `sy_le`
- **`RoadWeakBaseFiniteEqSlow`** + The finite forms for terms and for canonical codes, part 1: slowing down a finite descent of expressions. `slow`
- **`RoadWeakBaseFiniteSets`** + The finite form of covering and the system with variables for sets. `s_of_flm`
- **`RoadWeakBaseFiniteSetsCode`** + The system S with set variables: bounds for the values of terms, set terms and formulas, in every model of RCA₀. `ev_leS`
- **`RoadWeakBaseFiniteSetsSlow`** + Slowing down a descent of notations with φ_0 and φ_1, in every model of RCA₀. `clock`
- **`RoadWeakBaseFiniteSetsTape`** + The number of rows of the tapes for the notations of the system S, in every model of RCA₀. `Lo`
- **`RoadWeakBaseFiniteSetsTree`** + The system S with set variables: the size of the trees in the reduction, in every model of RCA₀. `step_wg`
- **`RoadWeakBaseFiniteTerms`** + The finite form of Kruskal's theorem for terms with symbols of 1 and 3 places, and the system with variables for sets. `ftmSent`
- **`RoadWeakBaseFiniteTermsMap`** + The finite form for terms, part 1: symbols, and descents of notations as sequences of small terms, in every model of RCA₀. `sy_Qs`
- **`RoadWeakBaseFnfAri`** The finite form of covering as a sentence without a set variable. `ffmArSent`
- **`RoadWeakBaseFnfArl`** Formulas without set variables: lists, scripts, sources, the tree of a source, the embedding.
- **`RoadWeakBaseFnfArp`** Formulas without set variables: the parser, recognized tapes, covering.
- **`RoadWeakBaseFnfArr`** One formula without a set variable for all models of RCA₀. `AfF.rec1`
- **`RoadWeakBaseFnfArw`** Formulas without set variables: rows, bases, the rows of a source.
- **`RoadWeakBaseFnfMain`** The finite form of covering excludes a derivation of the empty sequent, in every model of RCA₀. `pat_of_ffm`
- **`RoadWeakBaseFnfPa`** "the usual Peano arithmetic does not derive ⊥" without a set variable. `paArSent`
- **`RoadWeakBaseFnfPow`** Powers, and a bound for the values of terms, in every model of RCA₀. `ev_le`
- **`RoadWeakBaseFnfSen`** The finite form of covering as a sentence, and RCA₀ derives that it excludes a derivation of the empty sequent. `ffmSent`
- **`RoadWeakBaseFnfStd`** The finite form of covering is true on ℕ. `ffmB_nat`
- **`RoadWeakBaseFnfTape`** The number of rows of the tape of a notation below ε₀, in every model of RCA₀. `lw_ns`
- **`RoadWeakBaseFnfTree`** The system PAT: the size of the trees in the reduction, in every model of RCA₀. `step_wg`
- **`RoadWeakBaseFnlMain`** The finite form of covering with at most k + i rows, in every model of RCA₀. `pat_of_flm`
- **`RoadWeakBaseFnlSen`** The finite form of covering with at most k + i rows, as a sentence without a set variable. `flmArSent`
- **`RoadWeakBaseFnlSlow`** Slowing down a descent of notations below ε₀, in every model of RCA₀. `cN_sf`
- **`RoadWeakBaseFnlStd`** The finite form with k + i rows for the tapes of the library, and an example. `flm_tapes`
- **`RoadWeakBaseForParse`** Print, the parser and the canonical codes by one formula in all models of RCA₀. `dfPrs`
- **`RoadWeakBaseForRow`** Rows, bases and the rows of a source by one formula in all models of RCA₀.
- **`RoadWeakBaseFosCan`** One formula for all models: words, tidy, real, the canonical source. `dcan`
- **`RoadWeakBaseFosList`** One formula for all models: lists.
- **`RoadWeakBaseFosNot`** One formula for all models: notations, the comparator, the operations on sums.
- **`RoadWeakBaseFosScr`** One formula for all models: scripts, read, sources, the order of sources. `dsLt`
- **`RoadWeakBaseFuUpName`** + The upper side for all terms over c, g, h, k, f, part 1: names for sets of terms. `quo_mem5`
- **`RoadWeakBaseFuUpSen`** + The upper side for all terms over c, g, h, k, f, part 3: the sentences, and the derivation in RCA₀. `Uni.ft_fu`
- **`RoadWeakBaseFuUpSep`** + Kruskal's theorem for the trees over Σ, KT(Σ), is not derivable from Kruskal's theorem for the terms over c, g, h, k, f, in ACA₀ with induction for all formulas. `full_fu`
- **`RoadWeakBaseFuUpVal`** + The upper side for all terms over c, g, h, k, f, part 2: the values of the names, in the system F. `V_quo5`
- **`RoadWeakBaseGamUpBoxDef`** + The well-order for the terms of `ntSent`, upper side: names with boxes, their values, and the quotients. `nc`
- **`RoadWeakBaseGamUpBoxKeep`** + The well-order for the covering of all recognized tapes, upper side: the quotient W/t loses no term in which t is not embedded. `keep`
- **`RoadWeakBaseGamUpBoxMg`** + The well-order for the covering of all recognized tapes, upper side: the values of the good names are in M_Γ. `mg_V`
- **`RoadWeakBaseGamUpBoxTop`** + The well-order for the covering of all recognized tapes, upper side: the first step. `nm_first`
- **`RoadWeakBaseGamUpDn`** + The well-order for the terms of `ntSent`, upper side: Lemma 5 in the kinds 0 and 1. `nx_new`
- **`RoadWeakBaseGamUpEnd`** + The well-order for the terms of `ntSent`, upper side: the end, from an abstract system of names. `good_of_sys`
- **`RoadWeakBaseGamUpFin`** + The well-order for the terms of `ntSent`: both directions over RCA₀, and the separations above it. `Uni.mg_nt`
- **`RoadWeakBaseGamUpHit`** + The well-order for the terms of `ntSent`, upper side: the quotient by c, and the replaced box. `down_c`
- **`RoadWeakBaseGamUpK2`** + The well-order for the terms of `ntSent`, upper side: Lemma 5 in kind 2, and for all terms. `down2`
- **`RoadWeakBaseGamUpLabDef`** + The well-order for the terms behind all recognized tapes, upper side: the sets of labels, part 1: names, elements, quotients. `pU`
- **`RoadWeakBaseGamUpLabMap`** + The well-order for the terms behind all recognized tapes, upper side: the sets of labels, part 3: the map into a quotient. `map_in`
- **`RoadWeakBaseGamUpLabRef`** + The well-order for the terms behind all recognized tapes, upper side: the sets of labels, part 4: the order in a quotient. `map_le`
- **`RoadWeakBaseGamUpLabSys`** + The well-order for the terms of `ntSent`, upper side: the sets of labels, last part: the class `LS`. `lsOf`
- **`RoadWeakBaseGamUpLabVal`** + The well-order for the terms behind all recognized tapes, upper side: the sets of labels, part 2: values, and why they go down. `val_dn`
- **`RoadWeakBaseGamUpNm`** + The well-order for the terms of `ntSent`, upper side: the good names, and the bounds for their members. `Iv`
- **`RoadWeakBaseGamUpSep`** + Separations above Kruskal's theorem for the terms of `ntSent`, from one hypothesis. `full_nt`
- **`RoadWeakBaseGamUpSys`** + The well-order for the covering of all recognized tapes, upper side: the system of names, from Lemma 5. `upSys`
- **`RoadWeakBaseGamUpVal`** + The well-order for the terms of `ntSent`, upper side: the values and Γ. `gam_low`
- **`RoadWeakBaseGfSen`** + Kruskal's theorem for one constant and symbols with 1 and 3 places in place of KT(Σ). `nd_stp0WO_prv`
- **`RoadWeakBaseGtsDrv`** + The system S with set variables and its derivations as codes, in every model of RCA₀. `Der`
- **`RoadWeakBaseGtsDv`** + The system S: derived rules, and A, ¬A for every formula, inside every model of RCA₀. `Dv`
- **`RoadWeakBaseGtsFml`** + The system S with set variables: which numbers are formulas, and their values, in every model of RCA₀. `Fm`
- **`RoadWeakBaseGtsHilDrv`** + Derivations of the usual second-order arithmetic with comprehension axioms, as codes, and their translation to S, inside every model of RCA₀. `hder_bot`
- **`RoadWeakBaseGtsHilFm`** + The formulas of the usual second-order arithmetic (set variables, no set terms) as codes, in every model of RCA₀. `Hf`
- **`RoadWeakBaseGtsHilSen`** + "the usual second-order arithmetic with comprehension axioms does not derive ⊥" as a sentence of second-order arithmetic. `nd_u2_prv`
- **`RoadWeakBaseGtsRed`** + The system S with set variables: the reduction, in every model of RCA₀. `s_of_gam`
- **`RoadWeakBaseGtsSen`** + "S has no derivation of the empty sequent" as a sentence of second-order arithmetic. `nd_s_prv`
- **`RoadWeakBaseGtsStd`** + S and the usual system on ℕ: what is derived is true for all sets of numbers. `der_true`
- **`RoadWeakBaseGtsSum`** + The natural sum and two functions on the notations with the binary Veblen function, in every model of RCA₀. `vn_vs`
- **`RoadWeakBaseGtsTre`** + The system S: closed trees, their end sequents and notations, in every model of RCA₀. `vn_dO`
- **`RoadWeakBaseGtsTrm`** + The system S with set variables: terms and formulas as codes, in every model of RCA₀. `Cm`
- **`RoadWeakBaseGtzAri`** "PAT has no derivation of the empty sequent" as an arithmetical sentence. `patArSent`
- **`RoadWeakBaseGtzCtl`** The system PAT: controls for the definition of a derivation, in every model of RCA₀. `free_empty`
- **`RoadWeakBaseGtzDrv`** The system PAT and its derivations as codes, in every model of RCA₀. `der_ax`
- **`RoadWeakBaseGtzHilDrv`** Derivations of the usual Peano arithmetic as codes, and their translation to PAT, inside every model of RCA₀. `hder_ax`
- **`RoadWeakBaseGtzHilFm`** The formulas of the usual Peano arithmetic as codes, in every model of RCA₀. `hf_fa`
- **`RoadWeakBaseGtzHilIdn`** A, ¬A for every formula code of PAT, inside every model of RCA₀. `ex_ind`
- **`RoadWeakBaseGtzHilSen`** "the usual Peano arithmetic does not derive ⊥" as a sentence of second-order arithmetic. `paSent`
- **`RoadWeakBaseGtzHilStd`** The coded system and the usual Peano arithmetic on mathlib's formulas. `pa_hder`
- **`RoadWeakBaseGtzRed`** The system PAT: the reduction, in every model of RCA₀. `step`
- **`RoadWeakBaseGtzSen`** "PAT has no derivation of the empty sequent" as a sentence of second-order arithmetic. `patSent`
- **`RoadWeakBaseGtzStdPa`** What the usual Peano arithmetic derives, PAT derives. `pa_pat`
- **`RoadWeakBaseGtzStdRef`** The usual Peano arithmetic, written without a look at the text of `gentzen-rca` for G7.
- **`RoadWeakBaseGtzStdTr`** PAT: the formulas of the usual Peano arithmetic as codes of PAT. `co_inst`
- **`RoadWeakBaseGtzStdTru`** PAT on ℕ: what is derived is true. `der_true`
- **`RoadWeakBaseGtzSum`** The system PAT: the natural sum of the notations below ε₀, in every model of RCA₀. `nadd_lt_left`
- **`RoadWeakBaseGtzTre`** The system PAT: closed trees, their end sequents and notations, in every model of RCA₀. `in_nfls`
- **`RoadWeakBaseGtzTrm`** The system PAT: terms and formulas as codes, in every model of RCA₀. `sub_ex`
- **`RoadWeakBaseHndAca`** ACA₀ at the level with one named map. `pw_iff`
- **`RoadWeakBaseHndFst`** One infinite order whose first ω elements are given as a sequence. `lea_iff_fst`
- **`RoadWeakBaseHndMin`** Minimal elements of sets of copies, for a fixed number of places. `min_fix`
- **`RoadWeakBaseHndNam`** The map ξ ↦ β + ξ for β with a fixed number of terms. `lea_fix`
- **`RoadWeakBaseHndPla`** Minimal elements of sets of copies in ω^X are IΣ⁰₂, not BΣ⁰₂. `minB_iff`
- **`RoadWeakBaseHndSen`** The remarks on strength as sentences derivable in RCA₀. `fst_prv`
- **`RoadWeakBaseInduct`** Π⁰₁ induction, least numbers, bounding, coded functions.
- **`RoadWeakBaseKcnSen`** The case of Kruskal's theorem for canonical codes, part 2: the sentences, and derivations in RCA₀. `covc_gf_prv`
- **`RoadWeakBaseKcnSrc`** The case of Kruskal's theorem for canonical codes, part 1: canonical sources for the terms over c, g, f, in every model of RCA₀. `J_can`
- **`RoadWeakBaseKpiAx`** + Π¹₁-CA₀ as a set of sentences. `PI1`
- **`RoadWeakBaseKpiCap`** + ACA₀ derives that covering implies its finite form. `sb_RR`
- **`RoadWeakBaseKpiFfm`** + Covering and its finite form as sentences. `cov_ffm_aca`
- **`RoadWeakBaseKpiMain`** + Π¹₁-CA₀ derives KT(Σ), the well-order of the canonical codes and the covering of recognized tapes. `pi1_kt`
- **`RoadWeakBaseKpiMin`** + The minimal bad sequence, in every model of Π¹₁-CA₀. `leftmost`
- **`RoadWeakBaseKpiNat`** + KT(Σ), the well-order of the codes, covering and its finite forms are true on ℕ, by soundness. `kt_true`
- **`RoadWeakBaseKpiThin`** + Thinning a sequence with arithmetical comprehension. `thin`
- **`RoadWeakBaseKrsMain`** The chain KT_ℓ(3) ⇒ KT(Σ) ⇒ well-order in RCA₀, with all meanings written out. `ktl_main`
- **`RoadWeakBaseKrsSent`** KT_ℓ(3) as one sentence, and RCA₀ derives: KT_ℓ(3) implies KT(Σ) and the well-order. `ktlX`
- **`RoadWeakBaseKruKt`** Kruskal's theorem for branching degree at most three, KT(Σ), and the canonical codes. `kt_of_ktl`
- **`RoadWeakBaseKruStd`** Kruskal's theorem with labels on the standard numbers.
- **`RoadWeakBaseKruTree`** Ordered trees with labels in a quasi-order, their embedding, and the principle of Kruskal for a bounded branching degree. `kem_printed`
- **`RoadWeakBaseKswSen`** + A symbol with two exchangeable places, part 2: the sentence, and derivations in RCA₀. `swSent`
- **`RoadWeakBaseKswSrc`** + A symbol with two exchangeable places, part 1: canonical sources with sorted sums, in every model of RCA₀. `exm_nn`
- **`RoadWeakBaseKtOrdADrv`** + Second-order arithmetic on codes with the rule of transfinite induction along the system M_Γ, in every model of RCA₀. `lc_eq`
- **`RoadWeakBaseKtOrdAEnd`** + Kruskal's theorem for all terms over c, g, h, k, f is not derivable from the well-order of M_Γ, in ACA₀ with induction for all formulas. `con_ft_prv`
- **`RoadWeakBaseKtOrdAFal`** + The system S with transfinite induction along the system M_Γ: a closed tree for each instance of a true formula ¬Λ(m,n), in every model of RCA₀. `fq_spec`
- **`RoadWeakBaseKtOrdAGMain`** + Gödel's second theorem for ACA₀ with induction for all formulas and transfinite induction along the system M_Γ. `dt_ti`
- **`RoadWeakBaseKtOrdAGPi`** + The derivations of S with the rule TI along the system M_Γ as ∃z θ, and the consistency as ∀z θ. `pDer`
- **`RoadWeakBaseKtOrdAGThy`** + ACA₀ with induction for all formulas and transfinite induction along the system M_Γ. `TMg`
- **`RoadWeakBaseKtOrdAOrd`** + Transfinite induction along the system M_Γ, part 1: membership in M_Γ is given by formulas ∃x θ, θ bounded. `pMg`
- **`RoadWeakBaseKtOrdARed`** + The system S with transfinite induction along the system M_Γ: the reduction, in every model of RCA₀. `step_ti`
- **`RoadWeakBaseKtOrdASum`** + The heights of the reduction in F, in every model of RCA₀. `pos_lt`
- **`RoadWeakBaseKtOrdATre`** + The system S with transfinite induction along the system M_Γ: closed trees, their end sequents and heights, in every model of RCA₀. `NL`
- **`RoadWeakBaseKtOrdBDrv`** + Second-order arithmetic on codes with the rule of transfinite induction along the system F, in every model of RCA₀. `lc_eq`
- **`RoadWeakBaseKtOrdBEnd`** + Kruskal's theorem for the trees over Σ, KT(Σ), is not derivable from the well-order of F, in ACA₀ with induction for all formulas. `con_kk_prv`
- **`RoadWeakBaseKtOrdBFal`** + The system S with transfinite induction along the system F: a closed tree for each instance of a true formula ¬Λ(m,n), in every model of RCA₀. `fq_spec`
- **`RoadWeakBaseKtOrdBGMain`** + Gödel's second theorem for ACA₀ with induction for all formulas and transfinite induction along the system F. `dt_ti`
- **`RoadWeakBaseKtOrdBGPi`** + The derivations of S with the rule TI along the system F as ∃z θ, and the consistency as ∀z θ. `pDer`
- **`RoadWeakBaseKtOrdBGThy`** + ACA₀ with induction for all formulas and transfinite induction along the system F. `TFt`
- **`RoadWeakBaseKtOrdBOrd`** + Transfinite induction along the system F, part 1: membership in F is given by formulas ∃x θ, θ bounded. `pFt`
- **`RoadWeakBaseKtOrdBRed`** + The system S with transfinite induction along the system F: the reduction, in every model of RCA₀. `step_ti`
- **`RoadWeakBaseKtOrdBSum`** + The heights of the reduction in K, in every model of RCA₀. `pos_lt`
- **`RoadWeakBaseKtOrdBTre`** + The system S with transfinite induction along the system F: closed trees, their end sequents and heights, in every model of RCA₀. `NL`
- **`RoadWeakBaseKtOrdF`** + The lower side for all terms over c, g, h, k, f: the system F, the map to the terms, and fuSent ⟹ ftSent over RCA₀. `Fts`
- **`RoadWeakBaseKtOrdK`** + The lower side for Kruskal's theorem over Σ: the system K, the map to the trees, and ktSent ⟹ kkSent over RCA₀. `Kks`
- **`RoadWeakBaseKtOrdTop`** + The systems M_Γ, F and K one above the other. `mg_kapF`
- **`RoadWeakBaseKtUpCDrv`** + Second-order arithmetic on codes with the rule of transfinite induction along the system K, in every model of RCA₀. `lc_eq`
- **`RoadWeakBaseKtUpCEnd`** + Kruskal's theorem for the trees over Σ, KT(Σ), is not derivable from the well-order of K, in ACA₀ with induction for all formulas. `con_kp_prv`
- **`RoadWeakBaseKtUpCFal`** + The system S with transfinite induction along the system K: a closed tree for each instance of a true formula ¬Λ(m,n), in every model of RCA₀. `fq_spec`
- **`RoadWeakBaseKtUpCGMain`** + Gödel's second theorem for ACA₀ with induction for all formulas and transfinite induction along the system K. `dt_ti`
- **`RoadWeakBaseKtUpCGPi`** + The derivations of S with the rule TI along the system K as ∃z θ, and the consistency as ∀z θ. `pDer`
- **`RoadWeakBaseKtUpCGThy`** + ACA₀ with induction for all formulas and transfinite induction along the system K. `TKk`
- **`RoadWeakBaseKtUpCOrd`** + Transfinite induction along the system K, part 1: membership in K is given by formulas ∃x θ, θ bounded. `pKk`
- **`RoadWeakBaseKtUpCRed`** + The system S with transfinite induction along the system K: the reduction, in every model of RCA₀. `step_ti`
- **`RoadWeakBaseKtUpCSum`** + The heights of the reduction in K⁺, in every model of RCA₀. `pos_lt`
- **`RoadWeakBaseKtUpCTop`** + The systems K and K⁺ one above the other. `kk_w0`
- **`RoadWeakBaseKtUpCTre`** + The system S with transfinite induction along the system K: closed trees, their end sequents and heights, in every model of RCA₀. `NL`
- **`RoadWeakBaseKtUpLow`** + The lower side for Kruskal's theorem over Σ with all four atoms: the system K⁺, the map to the trees, and ktSent ⟹ kpSent over RCA₀. `Kps`
- **`RoadWeakBaseKtUpName`** + The upper side for Kruskal's theorem over Σ, part 1: names for sets of trees. `quo_memT`
- **`RoadWeakBaseKtUpSen`** + The upper side for Kruskal's theorem over Σ, part 3: the sentences, and the derivation in RCA₀. `Uni.kp_kt_prv`
- **`RoadWeakBaseKtUpVal`** + The upper side for Kruskal's theorem over Σ, part 2: the values of the names, in the system K⁺. `om`
- **`RoadWeakBaseKtcLow`** The case of Kruskal's theorem, part 4: from recognized tapes to terms, in every model of RCA₀. `G_leg`
- **`RoadWeakBaseKtcSen`** The case of Kruskal's theorem, part 5: the sentences, and derivations in RCA₀. `ntSent`
- **`RoadWeakBaseKtcTree`** The case of Kruskal's theorem, part 1: small signatures, and trees of sources as terms of a small signature, in every model of RCA₀. `Nt`
- **`RoadWeakBaseKtcUp`** The case of Kruskal's theorem, part 2: from terms to recognized tapes, in every model of RCA₀. `D_refl`
- **`RoadWeakBaseKtcWord`** The case of Kruskal's theorem, part 3: words that write a label into an exponent, in every model of RCA₀. `rd_Bw`
- **`RoadWeakBaseLadOrdGen`** + The order types of the ladder, part 2: one theorem for all systems. `cE_r`
- **`RoadWeakBaseLadOrdOrd`** + The order types of the ladder, part 1: the ordinals. `R_gt_a`
- **`RoadWeakBaseLadOrdType`** + The order types of the ladder, part 3: M_ℓ, M_Γ, F, K and K⁺. `ml_type`
- **`RoadWeakBaseLadUseCone`** + Use of the maximal order types, part 3: where the bounds end. `class_large`
- **`RoadWeakBaseLadUseGen`** + Use of the maximal order types, part 1: heights and sets of values. `Names.rank_lt`
- **`RoadWeakBaseLadUseTape`** + Use of the maximal order types, part 2: recognized tapes. `rec_height`
- **`RoadWeakBaseLgsStd`** On ℕ the legal sources of the models are the legal sources of the library. `lg_bij`
- **`RoadWeakBaseLinCod`** RCA₀ derives: KT(Σ) implies that the canonical codes are a well-order. `codSent`
- **`RoadWeakBaseLinDfn`** One formula for a relation or a function given in all models of RCA₀. `Df.rec1`
- **`RoadWeakBaseLinKt`** KT(Σ) as a short formula. `ktX`
- **`RoadWeakBaseLinSrc`** RCA₀ derives: KT(Σ) implies that no sequence of sources descends. `srcSent`
- **`RoadWeakBaseLinTree`** Trees, the embedding and KT(Σ) as formulas; from formulas to a derivation in RCA₀. `prv_imp`
- **`RoadWeakBaseLoeMap`** The notations below ε₀ go into the canonical codes, in every model of RCA₀. `eps_nd_src`
- **`RoadWeakBaseLoeSen`** RCA₀ derives: if no sequence of canonical codes descends, then no sequence of notations below ε₀ descends. `nd_eps_prv`
- **`RoadWeakBaseLoeStd`** On ℕ the notations are exactly the Cantor normal forms below ε₀. `eps_type`
- **`RoadWeakBaseLokStd`** On ℕ "look the same" of the models is `Same` of the level `rep S`. `look_core`
- **`RoadWeakBaseLopNot`** Notations with the ternary Veblen function go into the canonical codes, in every model of RCA₀. `cC_sV`
- **`RoadWeakBaseLopSen`** RCA₀ derives: if no sequence of canonical codes descends, then no sequence of notations below φ(1,0,0,0) descends, and none below Γ₀. `nd_phi_prv`
- **`RoadWeakBaseLopStd`** On ℕ the notations with the ternary Veblen function have the order type φ(1,0,0,0), those with the binary function Γ₀. `phi_type`
- **`RoadWeakBaseLsnLie`** `Lies` and `Few` in the models, for ω·ξ and for ξ ↦ β + ξ. `LookM`
- **`RoadWeakBaseLsnList`** The restriction theorem of the models on ℕ from `closed_parts`, with the finite lists. `list_core`
- **`RoadWeakBaseLsnPat`** The patterns for ξ ↦ β + ξ are one set of the model. `cut_ex`
- **`RoadWeakBaseLsnSen`** The set of patterns for ξ ↦ β + ξ, `Lies` and `Few`, as sentences derivable in RCA₀. `repS_prv`
- **`RoadWeakBaseLstStd`** On ℕ least copies of closed tuples are the least copies of `rep S`, for ω·ξ and for ξ ↦ β + ξ. `copM_level`
- **`RoadWeakBaseMTypeOrd`** + The ordinals of the expressions of the system M, the part on ordinals. `xi_eq`
- **`RoadWeakBaseMTypePhi`** + The function φ with several places that names the order types is the usual one. `phi_V`
- **`RoadWeakBaseMTypeRank`** + The system M has on ℕ the order type φ(1,1,1,0). `mo_type`
- **`RoadWeakBaseMain`** The result in one theorem, and the check on ℕ. `rca_main`
- **`RoadWeakBaseMaxTyDef`** + Maximal order types, part 1: the definition, and two rules. `ext_of_map`
- **`RoadWeakBaseMaxTyRow`** + Maximal order types, part 2: trees and terms. `kt_max`
- **`RoadWeakBaseMaxTyTape`** + Maximal order types, part 3: the coverings of tapes, and the lowest row. `cod_max`
- **`RoadWeakBaseMifFun`** Lists of minimal copies by one function, in every model of RCA₀. `idx_fun`
- **`RoadWeakBaseMifList`** Each pattern has finitely many minimal copies, in every model of RCA₀. `min_list`
- **`RoadWeakBaseMifSen`** Finitely many minimal copies, as sentences derivable in RCA₀. `finX_prv`
- **`RoadWeakBaseMifStd`** Minimal copies and the order of the names, in the model ℕ. `minD_true`
- **`RoadWeakBaseModel`** Models of RCA₀, nonstandard ones included. `Model`
- **`RoadWeakBaseNamCmp`** One function that compares the least copies for ξ ↦ β + ξ gives IΣ⁰₂. `isig_of_cmp`
- **`RoadWeakBaseNamLea`** Least copies for ξ ↦ β + ξ are BΣ⁰₂. `lea_iff`
- **`RoadWeakBaseNamLow`** Least copies for ξ ↦ β + ξ give BΣ⁰₂. `bnd_of_lea`
- **`RoadWeakBaseNamMul`** The map ω·ξ on all names over every infinite well-order gives ACA₀. `ca_iff_mul`
- **`RoadWeakBaseNamRel`** The level with one named map ξ ↦ β + ξ inside a model of RCA₀. `ClosedB`
- **`RoadWeakBaseNamSbd`** Tools for the converse, from IΣ⁰₂ to one comparing set. `sbd`
- **`RoadWeakBaseNamStd`** On ℕ the level with β + ξ in a model is the level `rep (β + ·)`. `closedB_true`
- **`RoadWeakBaseNamTab`** One set compares the least copies for ξ ↦ β + ξ iff IΣ⁰₂. `cmp_iff`
- **`RoadWeakBaseNextEpsMap`** + From the covering to the next epsilon number, part 2: the map from notations to terms, and its law, in every model of RCA₀. `II_refl`
- **`RoadWeakBaseNextEpsNot`** + From the covering to the next epsilon number, part 1: nested Cantor normal forms over the canonical codes and one point above them, in every model of RCA₀. `nfw_lin`
- **`RoadWeakBaseNextEpsSen`** + From the covering to the next epsilon number, part 3: the sentences, derivations in RCA₀, and the separation from one hypothesis. `sw_next_prv`
- **`RoadWeakBaseNtOrdMap`** + The well-order for the terms behind all recognized tapes, part 2: the map from M_Γ to the terms, and ntSent ⟹ mgSent over RCA₀. `el_ne`
- **`RoadWeakBaseNtOrdSys`** + The well-order for the terms behind all recognized tapes, part 1: the system M_Γ, in every model of RCA₀. `Mgs`
- **`RoadWeakBaseNtyIso`** The names with sums and marks as an order ω^Y. `nm_eq`
- **`RoadWeakBaseNtyOm`** The restriction table for closed sets, with well-orders of the form ω^Y only. `lam_iso`
- **`RoadWeakBaseNtySen`** The form of the names, and the restriction table for closed sets, as sentences derivable in RCA₀. `eq_prv`
- **`RoadWeakBaseOccCls`** Finite closed supersets for ξ ↦ β + ξ, in every model of RCA₀. `closed_sup`
- **`RoadWeakBaseOccCmp`** Comparison of least copies for patterns given as abstract data; the data on ℕ. `cmpP_iff`
- **`RoadWeakBaseOccDat`** Patterns of the level with ξ ↦ β + ξ as abstract data, in every model of RCA₀. `dat_iff`
- **`RoadWeakBaseOccLow`** One set that decides occurrence for ξ ↦ β + ξ gives IΣ⁰₂, in every model of RCA₀. `isig_of_occ`
- **`RoadWeakBaseOccSen`** Occurrence and closed supersets for ξ ↦ β + ξ, as sentences derivable in RCA₀. `occB_prv`
- **`RoadWeakBaseOccUp`** One set decides occurrence for ξ ↦ β + ξ iff IΣ⁰₂, in every model of RCA₀. `occ_iff`
- **`RoadWeakBaseOmcBel`** Occurrence below a name, for the map ω·ξ over ω + Y. `occ_below`
- **`RoadWeakBaseOmcDat`** Copies for the map ω·ξ over ω + Y, and one function for the canonical tuple of each datum. `cop_iff`
- **`RoadWeakBaseOmcMin`** Minimal elements for the level with the map ω·ξ are IΣ⁰₂. `minM_iff`
- **`RoadWeakBaseOmcNam`** The level with the map ω·ξ over ω + Y in every model of RCA₀. `lea_mul`
- **`RoadWeakBaseOmcRec`** Maps between names that keep all patterns come from increasing maps of the orders. `rec_mul`
- **`RoadWeakBaseOmcSen`** The level with the map ω·ξ over ω + Y, as sentences derivable in RCA₀. `supM_prv`
- **`RoadWeakBaseOmega`** ℕ with the computable sets is a model of RCA₀.
- **`RoadWeakBaseOmrAca`** One function to all least copies, for the map ω·ξ over ω + Y. `leaFM_iff_fst`
- **`RoadWeakBaseOmrIso`** Representation and isomorphism in every model of RCA₀, for both maps. `isoB_iff`
- **`RoadWeakBaseOmrRep`** Recovery and the restriction theorem on ℕ, against `rep S`, for ω·ξ and for ξ ↦ β + ξ. `keepM_true`
- **`RoadWeakBaseOmrSen`** One function to all least copies, isomorphism and representation, as sentences derivable in RCA₀. `leaFM_prv`
- **`RoadWeakBaseOmrStd`** On ℕ the level with ω·ξ over ω + Y is the level `rep (ω · ·)`. `closedM_true`
- **`RoadWeakBaseOmrSys`** Names against the level `rep S` on ℕ, once for both maps. `keep_core`
- **`RoadWeakBaseOnlGap`** ξ ↦ β + ξ: which patterns have a copy depends on the gaps between the exponents of β. `has_of_gaps`
- **`RoadWeakBaseOnlMap`** ξ ↦ β + ξ: least tuples that contain β, in two worlds. `typB_two`
- **`RoadWeakBaseOnlSen`** ξ ↦ β + ξ: when one list serves two worlds, as sentences derivable in RCA₀. `same_prv`
- **`RoadWeakBaseOnlSrv`** ξ ↦ β + ξ: worlds with the same patterns have the same lists. `ord_iff`
- **`RoadWeakBaseOnlStd`** On ℕ, `Lies` and `Few` of the models against `Level.Lies` and `Level.Few` of `rep S`. `cop_dat`
- **`RoadWeakBaseOnlTwo`** ξ ↦ β + ξ: exactly when one list serves two worlds. `srv_top`
- **`RoadWeakBaseOrdACov`** + Weak base: the covering of tapes on the larger class `OrdA`, against the one for recognized tapes. `covA_cone`
- **`RoadWeakBasePatCov`** + Patterns of resemblance of order 2 and Kruskal's theorem, part 7: embedded gives covered, in every model of RCA₀.
- **`RoadWeakBasePatEq`** + Patterns of resemblance of order 2 and Kruskal's theorem, part 10: the equivalences in RCA₀. `gfPat_iff_prv`
- **`RoadWeakBasePatIff`** + Patterns of resemblance of order 2 and Kruskal's theorem, part 8: embedded iff covered, in every model of RCA₀. `cov_iff_emb`
- **`RoadWeakBasePatLaw`** + Patterns of resemblance of order 2 and Kruskal's theorem, part 5: the words that code patterns, in every model of RCA₀. `W_law`
- **`RoadWeakBasePatMap`** + Patterns of resemblance of order 2 and Kruskal's theorem, part 2: embedded iff covered, on ℕ. `le_iff_cov`
- **`RoadWeakBasePatNat`** + Patterns of resemblance of order 2 and Kruskal's theorem, part 9: what `patSent` says on ℕ. `pat_std`
- **`RoadWeakBasePatRef`** + Patterns of resemblance of order 2 and Kruskal's theorem, part 4: covered gives embedded, in every model of RCA₀. `emb_of_cov`
- **`RoadWeakBasePatSen`** + Patterns of resemblance of order 2 and Kruskal's theorem, part 6: the sentences, and what ACA₀ does not derive. `patSent`
- **`RoadWeakBasePatStd`** + Patterns of resemblance of order 2 and Kruskal's theorem, part 1: the map from terms to patterns, on ℕ. `pat_small`
- **`RoadWeakBasePatWord`** + Patterns of resemblance of order 2 and Kruskal's theorem, part 3: the words, in every model of RCA₀.
- **`RoadWeakBasePitArl`** + Decidable relations: lists, scripts, sources, the tree of a source, the embedding.
- **`RoadWeakBasePitArp`** + Decidable relations: the parser, recognized tapes, covering.
- **`RoadWeakBasePitArr`** + Decidable relations, one bounded formula for all models of RCA₀. `PfF.rec1`
- **`RoadWeakBasePitArw`** + Decidable relations: rows, bases, the rows of a source.
- **`RoadWeakBasePitCov`** + The finite forms of covering as sentences ∀k ∃w θ with bounded θ. `flmPi2`
- **`RoadWeakBasePitFin`** + A bound for the finite sequences of tapes, in every model of RCA₀. `le_rp`
- **`RoadWeakBasePitPat`** + "d is a derivation of PAT" and "d is a derivation of the usual Peano arithmetic" are decidable. `aDer`
- **`RoadWeakBasePitSen`** + The two consistency sentences as ∀x θ with bounded θ, and the four sentences together. `flmPi2_patPi1_prv`
- **`RoadWeakBaseRacDrv`** + The system S + TI and its derivations as codes, in every model of RCA₀.
- **`RoadWeakBaseRacFml`** + The system S + TI: which numbers are formulas, and their values, in every model of RCA₀. `tru_Lt`
- **`RoadWeakBaseRacRed`** + The system S + TI: the reduction, in every model of RCA₀. `step_ti`
- **`RoadWeakBaseRacSum`** + Natural sum, and two functions that serve as ω^x and ε_x, on the sums of the comparator of the canonical codes, in every model of RCA₀. `vn_vs`
- **`RoadWeakBaseRacTre`** + The system S + TI: closed trees, their end sequents and notations, in every model of RCA₀. `in_T`
- **`RoadWeakBaseRacTrm`** + The system S + TI: terms and formulas as codes, in every model of RCA₀. `mk`
- **`RoadWeakBaseRamAx`** + The clauses for ≺ on the notations below φ(1,0,0,0), and that they fix it, in every model of RCA₀. `ax_chi`
- **`RoadWeakBaseRamCla`** + The list V of the clauses for ≺ as sequents of S + TI, in every model of RCA₀. `cla`
- **`RoadWeakBaseRamDrv`** + The system S + TI and its derivations as codes, in every model of RCA₀. `dTi`
- **`RoadWeakBaseRamDv`** + The system S + TI: derived rules, and A, ¬A for every formula, inside every model of RCA₀. `DV.vx`
- **`RoadWeakBaseRamEmb`** + S is a part of S + TI. `der_emb`
- **`RoadWeakBaseRamFml`** + The system S + TI: which numbers are formulas, and their values, in every model of RCA₀. `tru_Lt`
- **`RoadWeakBaseRamHilDrv`** + Second-order arithmetic with arithmetical comprehension and transfinite induction below each notation < φ(1,0,0,0), in its usual form, and that its derivations go into S + TI. `hder_dv`
- **`RoadWeakBaseRamHilFm`** + The formulas of the usual second-order arithmetic with a function symbol χ for ≺, as codes, in every model of RCA₀. `tr`
- **`RoadWeakBaseRamHilSen`** + "second-order arithmetic with arithmetical comprehension and transfinite induction below φ(1,0,0,0) does not derive ⊥" as a sentence of second-order arithmetic. `utSent`
- **`RoadWeakBaseRamOrd`** + When a ternary Veblen term is a notation, in every model of RCA₀. `le_p2`
- **`RoadWeakBaseRamRed`** + The system S + TI: the reduction, in every model of RCA₀. `step_ti`
- **`RoadWeakBaseRamSen`** + `phiSent` and `ndSent` give that S + TI has no derivation of the empty sequent, in every model of RCA₀. `ram_of_phi`
- **`RoadWeakBaseRamSnt`** + "S + TI has no derivation of the empty sequent" as a sentence of second-order arithmetic. `tiSent`
- **`RoadWeakBaseRamSum`** + The natural sum, ω^(a+1) and ε_(a+1) on all notations with the ternary Veblen function, in every model of RCA₀. `ti_cut`
- **`RoadWeakBaseRamTre`** + The system S + TI: closed trees, their end sequents and notations, in every model of RCA₀. `in_T`
- **`RoadWeakBaseRamTrm`** + The system S + TI: terms and formulas as codes, in every model of RCA₀. `mk`
- **`RoadWeakBaseRasCla`** + The list V of the clauses for the order of the sums, as sequents of S + TI, in every model of RCA₀. `cla`
- **`RoadWeakBaseRasDrv`** + The system S + TI and its derivations as codes, in every model of RCA₀.
- **`RoadWeakBaseRasDv`** + The system S + TI: derived rules, and A, ¬A for every formula, inside every model of RCA₀. `DV.vx`
- **`RoadWeakBaseRasEmb`** + S is a part of S + TI. `der_emb`
- **`RoadWeakBaseRasFml`** + The system S + TI: which numbers are formulas, and their values, in every model of RCA₀. `tru_Lt`
- **`RoadWeakBaseRasHilDrv`** + Second-order arithmetic with arithmetical comprehension and transfinite induction up to each sum of the comparator of the canonical codes, in its usual form, and that its derivations go into S + TI. `hder_dv`
- **`RoadWeakBaseRasHilFm`** + The formulas of the usual second-order arithmetic with a function symbol χ for ≺, as codes, in every model of RCA₀. `tr`
- **`RoadWeakBaseRasHilSen`** + That this usual second-order arithmetic does not derive ⊥, as a sentence, and that RCA₀ derives it from "no sequence of canonical codes descends". `nd_uc_prv`
- **`RoadWeakBaseRasRed`** + The system S + TI: the reduction, in every model of RCA₀. `step_ti`
- **`RoadWeakBaseRasSnt`** + "S + TI along the sums of the comparator of the canonical codes has no derivation of the empty sequent" as a sentence of second-order arithmetic. `tcSent`
- **`RoadWeakBaseRasSum`** + Natural sum, and two functions that serve as ω^x and ε_x, on the sums of the comparator of the canonical codes, in every model of RCA₀. `vn_vs`
- **`RoadWeakBaseRasTab`** + The comparator of the canonical codes as the solution of a finite system of equations, in every model of RCA₀. `fs_bd`
- **`RoadWeakBaseRasTre`** + The system S + TI: closed trees, their end sequents and notations, in every model of RCA₀. `in_T`
- **`RoadWeakBaseRasTrm`** + The system S + TI: terms and formulas as codes, in every model of RCA₀. `mk`
- **`RoadWeakBaseRasUni`** + The clauses for the order of the sums determine χ, in every model of RCA₀. `sat_iff_lt`
- **`RoadWeakBaseRcmBlk`** Covering by the rows, part 7: all kid blocks, in every model of RCA₀. `blks`
- **`RoadWeakBaseRcmGood`** Covering by the rows, part 11: the theorems for canonical codes, in every model of RCA₀. `rcv_clash`
- **`RoadWeakBaseRcmKid`** Covering by the rows, part 6: one kid block, in every model of RCA₀. `Blk.rd`
- **`RoadWeakBaseRcmLink`** Covering by the rows, part 3: the links of a notation, in every model of RCA₀. `lw_read`
- **`RoadWeakBaseRcmMain`** Covering by the rows, part 8: the tree is read from the rows of a source, in every model of RCA₀. `rea_good`
- **`RoadWeakBaseRcmMap`** Covering by the rows, part 10: map of row positions ⇔ embedding of the trees, in every model of RCA₀. `map_of_emb`
- **`RoadWeakBaseRcmRead`** Covering by the rows, part 2: the tree read from the rows by pointers, in every model of RCA₀. `Reg.read`
- **`RoadWeakBaseRcmRel`** Covering by the rows, part 9: the relation, a map of row positions, in every model of RCA₀. `Slot`
- **`RoadWeakBaseRcmRow`** Covering by the rows, part 4: copies of rows, and the rows of L, in every model of RCA₀. `IsL`
- **`RoadWeakBaseRcmTree`** Covering by the rows, part 1: the tree of an expression, and its value, in every model of RCA₀. `gt`
- **`RoadWeakBaseRcmWord`** Covering by the rows, part 5: the rows of a word, letter by letter, in every model of RCA₀. `word_kid`
- **`RoadWeakBaseRcoCov`** The tree of a reading, part 3: covering is a relation between the rows, in every model of RCA₀. `cov_tre`
- **`RoadWeakBaseRcoForm`** The tree of a reading, part 1: renaming the letters of a word changes the script of the word only by the renaming, in every model of RCA₀. `sx_rd`
- **`RoadWeakBaseRcoRev`** With the order of the canonical codes reversed, the statement on descent is refuted in RCA₀.
- **`RoadWeakBaseRcoTree`** The tree of a reading, part 2: the tree of a tape is a function of its rows, in every model of RCA₀. `tree_rows`
- **`RoadWeakBaseReaBox`** The argument with boxes, for any measure. `box_no`
- **`RoadWeakBaseReaLow`** The restriction theorem for all numbers of points gives WO(ω^(ω²)), in every model of RCA₀. `rea_low`
- **`RoadWeakBaseReaSen`** The restriction theorem for all numbers of points, as sentences derivable in RCA₀. `rea_prv`
- **`RoadWeakBaseReaUp`** WO(ω^(ω²)) gives the restriction theorem for all numbers of points, in every model of RCA₀. `good_all`
- **`RoadWeakBaseRebLow`** The restriction theorem for ξ ↦ β + ξ is BΣ⁰₂ together with WO(ω^(ω²)), in every model of RCA₀. `reb_iff`
- **`RoadWeakBaseRebNum`** Canonical tuples for ξ ↦ β + ξ. `cano_low`
- **`RoadWeakBaseRebSen`** The restriction theorem for ξ ↦ β + ξ as a sentence. `reb_prv`
- **`RoadWeakBaseRebTyp`** The restriction theorem for ξ ↦ β + ξ as a statement in a model of RCA₀, and types of points. `typB_ex`
- **`RoadWeakBaseRebUp`** BΣ⁰₂ and WO(ω^(ω²)) give the restriction theorem for ξ ↦ β + ξ. `reb_up`
- **`RoadWeakBaseRefDep`** ξ ↦ β + ξ: how the finite list depends on the well-order. `srv_ini`
- **`RoadWeakBaseRefFix`** ξ ↦ β + ξ, a standard number m of points and a standard number of terms of β. `reb_fix`
- **`RoadWeakBaseRefLow`** ξ ↦ β + ξ, all β, a fixed number m of points: the lower bounds. `woq_of_two`
- **`RoadWeakBaseRefOne`** ξ ↦ β + ξ, all β, one point. `typ_one`
- **`RoadWeakBaseRefPad`** Filled names below ω^(ω²), and what the type of points with β among them shows. `fil_lt`
- **`RoadWeakBaseRefSen`** The restriction theorem for ξ ↦ β + ξ and a fixed number of points, as sentences. `rf_one_prv`
- **`RoadWeakBaseResDic`** If ω^ω is a well-order, sequences of k-tuples of names below ω^ω have good pairs, for each standard k. `dickson`
- **`RoadWeakBaseResLow`** The restriction theorem without named maps gives WO(ω^ω), in every model of RCA₀. `res_low`
- **`RoadWeakBaseResMul`** Types of finite sets of points for the level with the map ω·ξ, over ω + Y, in every model of RCA₀. `mul_map`
- **`RoadWeakBaseResMulSen`** The restriction theorem for the level with ω·ξ, as sentences derivable in RCA₀. `resM_prv`
- **`RoadWeakBaseResMulUp`** The restriction theorem for the level with ω·ξ, over ω + Y, is WO(ω^ω) for each standard number of points. `resM_iff`
- **`RoadWeakBaseResSen`** The restriction theorem without named maps, as sentences derivable in RCA₀. `res_prv`
- **`RoadWeakBaseResTyp`** Types of finite sets of points, for the level without named maps, in every model of RCA₀. `can_uniq`
- **`RoadWeakBaseResUp`** The restriction theorem without named maps from WO(ω^ω), in every model of RCA₀. `res_of_good`
- **`RoadWeakBaseRetBox`** A well-order of names with marks gives good pairs for tuples of names, in every model of RCA₀. `goodC`
- **`RoadWeakBaseRetClo`** The restriction theorem for the closed sets of names with sums and marks, for each number of points. `retC_iff`
- **`RoadWeakBaseRetCse`** The restriction theorem for the closed sets of names with sums and marks, as sentences derivable in RCA₀. `retC_prv`
- **`RoadWeakBaseRetDep`** ξ ↦ β + ξ: the finite list depends on β, already over the well-order ω. `no_common_base`
- **`RoadWeakBaseRetFix`** ξ ↦ β + ξ, β with a standard number of terms, and one number m of points of the model. `retF_iff`
- **`RoadWeakBaseRetLow`** Canonical tuples of names with marks, and the raised parts of a name over ω·m, in every model of RCA₀. `lowC_core`
- **`RoadWeakBaseRetMrg`** Merging two names, and the parts of a name over a product, in every model of RCA₀. `mrg_lt`
- **`RoadWeakBaseRetMul`** The restriction theorem for the level with ω·ξ and one number m of points, in every model of RCA₀. `retM_iff`
- **`RoadWeakBaseRetNam`** Good pairs give the restriction theorem for the closed sets of names with sums and marks. `resC_of_good`
- **`RoadWeakBaseRetOne`** The restriction theorem without named maps for one number m of points, in every model of RCA₀. `ret_iff`
- **`RoadWeakBaseRetSen`** The restriction theorem for one number m of points, as sentences derivable in RCA₀. `ret_prv`
- **`RoadWeakBaseRetTyp`** The restriction theorem at the level of the closed sets of names with sums and marks. `tyc_ex`
- **`RoadWeakBaseRetWo`** Well-orders of names over sums of orders. `sum_wo`
- **`RoadWeakBaseRstCov`** Covering of tapes and the finite form of the chain, in every model of RCA₀ (section 10 of the paper proof). `cov_good`
- **`RoadWeakBaseRstMore`** Finite objects: two additions to section 10. `cod_seed`
- **`RoadWeakBaseRstStd`** Printed tapes on the standard numbers.
- **`RoadWeakBaseSenClo`** The rest of the level of closed sets as sentences, derivable in RCA₀. `full_prv`
- **`RoadWeakBaseSenNam`** The strength of the level with one named map, as sentences derivable in RCA₀. `lea_prv`
- **`RoadWeakBaseSepDrv`** + Transfinite induction below K, part 2: the system PAT with the rule of transfinite induction along N₀, and its derivations as codes, in every model of RCA₀. `lc_eq`
- **`RoadWeakBaseSepFDrv`** + Second-order arithmetic on codes with the rule of transfinite induction along the canonical codes, in every model of RCA₀. `lc_eq`
- **`RoadWeakBaseSepFFal`** + The system S with transfinite induction along all canonical codes: a closed tree for each instance of a true formula ¬Λ(m,n), in every model of RCA₀. `fq_spec`
- **`RoadWeakBaseSepFGEnd`** + The first separation for ACA₀ with induction for all formulas. `con_mo_prv`
- **`RoadWeakBaseSepFGMain`** + Gödel's second theorem for ACA₀ with induction for all formulas and transfinite induction along the canonical codes. `dt_ti`
- **`RoadWeakBaseSepFGPi`** + The derivations of S with the rule TI along the canonical codes as ∃z θ, and the consistency as ∀z θ. `pDer`
- **`RoadWeakBaseSepFGThy`** + ACA₀ with induction for all formulas and transfinite induction along the canonical codes. `TCo`
- **`RoadWeakBaseSepFMap`** + The expressions of the canonical codes in the system M, with the order, in every model of RCA₀. `wr`
- **`RoadWeakBaseSepFRed`** + The system S with transfinite induction along all canonical codes: the reduction, in every model of RCA₀. `step_ti`
- **`RoadWeakBaseSepFSum`** + The heights of the reduction in M, in every model of RCA₀. `pos_lt`
- **`RoadWeakBaseSepFTre`** + The system S with transfinite induction along all canonical codes: closed trees, their end sequents and heights, in every model of RCA₀. `NL`
- **`RoadWeakBaseSepFal`** + Transfinite induction below K, part 5: a closed tree without cuts for each instance of a true formula ¬Λ(m,n), in every model of RCA₀. `fq_spec`
- **`RoadWeakBaseSepGEnd`** + The separation from one statement about the reduction. `sep_con`
- **`RoadWeakBaseSepGMain`** + The separation: Gödel's second theorem for Peano arithmetic with transfinite induction along N₀. `dt_ti`
- **`RoadWeakBaseSepGOrd`** + The separation: the order of N₀ as ∃z θ with θ bounded. `dCod`
- **`RoadWeakBaseSepGPi`** + The separation: the derivations of PAT with the rule TI along N₀ as ∃z θ, and the consistency as ∀z θ. `pDer`
- **`RoadWeakBaseSepGSep`** + Covering, and Kruskal's theorem with one more symbol, do not follow in ACA₀ from the well-order of the canonical codes. `next_not`
- **`RoadWeakBaseSepGThy`** + The separation: Peano arithmetic with transfinite induction along N₀, and what ACA₀ with "N₀ is a well-order" derives about numbers. `TLx`
- **`RoadWeakBaseSepHDrv`** + Second-order arithmetic on codes with the rule of transfinite induction along the system M, in every model of RCA₀. `lc_eq`
- **`RoadWeakBaseSepHEnd`** + The second separation for ACA₀ with induction for all formulas, from one hypothesis. `con_ml_prv`
- **`RoadWeakBaseSepHFal`** + The system S with transfinite induction along the system M: a closed tree for each instance of a true formula ¬Λ(m,n), in every model of RCA₀. `fq_spec`
- **`RoadWeakBaseSepHGMain`** + Gödel's second theorem for ACA₀ with induction for all formulas and transfinite induction along the system M. `dt_ti`
- **`RoadWeakBaseSepHGPi`** + The derivations of S with the rule TI along the system M as ∃z θ, and the consistency as ∀z θ. `pDer`
- **`RoadWeakBaseSepHGThy`** + ACA₀ with induction for all formulas and transfinite induction along the system M. `TMo`
- **`RoadWeakBaseSepHRed`** + The system S with transfinite induction along the system M: the reduction, in every model of RCA₀. `step_ti`
- **`RoadWeakBaseSepHSep`** + The second separation for ACA₀ with induction for all formulas. `full`
- **`RoadWeakBaseSepHSum`** + The heights of the reduction in M_ℓ, in every model of RCA₀. `pos_lt`
- **`RoadWeakBaseSepHTre`** + The system S with transfinite induction along the system M: closed trees, their end sequents and heights, in every model of RCA₀. `NL`
- **`RoadWeakBaseSepKDrv`** + Second-order arithmetic on codes with the rule of transfinite induction along the system M_ℓ, in every model of RCA₀. `lc_eq`
- **`RoadWeakBaseSepKEnd`** + Kruskal's theorem for the terms behind all recognized tapes is not derivable from the well-order of M_ℓ, in ACA₀ with induction for all formulas. `con_mg_prv`
- **`RoadWeakBaseSepKFal`** + The system S with transfinite induction along the system M_ℓ: a closed tree for each instance of a true formula ¬Λ(m,n), in every model of RCA₀. `fq_spec`
- **`RoadWeakBaseSepKGMain`** + Gödel's second theorem for ACA₀ with induction for all formulas and transfinite induction along the system M_ℓ. `dt_ti`
- **`RoadWeakBaseSepKGPi`** + The derivations of S with the rule TI along the system M_ℓ as ∃z θ, and the consistency as ∀z θ. `pDer`
- **`RoadWeakBaseSepKGThy`** + ACA₀ with induction for all formulas and transfinite induction along the system M_ℓ. `TMl`
- **`RoadWeakBaseSepKOrd`** + Transfinite induction along the system M_ℓ, part 1: membership in M_ℓ is given by formulas ∃x θ, θ bounded. `pMl`
- **`RoadWeakBaseSepKRed`** + The system S with transfinite induction along the system M_ℓ: the reduction, in every model of RCA₀. `step_ti`
- **`RoadWeakBaseSepKSum`** + The heights of the reduction in M_Γ, in every model of RCA₀. `pos_lt`
- **`RoadWeakBaseSepKTre`** + The system S with transfinite induction along the system M_ℓ: closed trees, their end sequents and heights, in every model of RCA₀. `NL`
- **`RoadWeakBaseSepMDrv`** + Over the system M in place of the canonical codes. `lc_eq`
- **`RoadWeakBaseSepMFal`** + Over the system M in place of the canonical codes. transfinite induction below K, part 5: a closed tree without cuts for each instance of a true formula ¬Λ(m,n), in every model of RCA₀. `fq_spec`
- **`RoadWeakBaseSepMGMain`** + Over the system M in place of the canonical codes. the separation: Gödel's second theorem for Peano arithmetic with transfinite induction along N₀. `dt_ti`
- **`RoadWeakBaseSepMGPi`** + Over the system M in place of the canonical codes. the separation: the derivations of PAT with the rule TI along N₀ as ∃z θ, and the consistency as ∀z θ. `pDer`
- **`RoadWeakBaseSepMGThy`** + Over the system M in place of the canonical codes. the separation: Peano arithmetic with transfinite induction along N₀, and what ACA₀ with "N₀ is a well-order" derives about numbers. `TLx`
- **`RoadWeakBaseSepMOrd`** + Transfinite induction below K, over the system M, part 1: the order N₀(M) is given by formulas ∃x θ, θ bounded. `pLam`
- **`RoadWeakBaseSepMRed`** + Over the system M in place of the canonical codes. transfinite induction below K, part 6: the reduction, in every model of RCA₀. `step`
- **`RoadWeakBaseSepMSep`** + The covering of the canonical codes does not follow in ACA₀ from Kruskal's theorem for the terms over c, g, h, f. `mnext_not`
- **`RoadWeakBaseSepMSum`** + Over the system M in place of the canonical codes. transfinite induction below K, part 3: the natural sum and ω^x for the notations of N, in every model of RCA₀. `nadd_lt_left`
- **`RoadWeakBaseSepMTre`** + Over the system M in place of the canonical codes. transfinite induction below K, part 4: closed trees, their end sequents and notations, in every model of RCA₀.
- **`RoadWeakBaseSepOrd`** + Transfinite induction below K, part 1: the order N₀ is given by formulas ∃x θ, θ bounded. `pLam`
- **`RoadWeakBaseSepRed`** + Transfinite induction below K, part 6: the reduction, in every model of RCA₀. `step`
- **`RoadWeakBaseSepSum`** + Transfinite induction below K, part 3: the natural sum and ω^x for the notations of N, in every model of RCA₀. `nadd_lt_left`
- **`RoadWeakBaseSepTre`** + Transfinite induction below K, part 4: closed trees, their end sequents and notations, in every model of RCA₀.
- **`RoadWeakBaseSigComp`** + A true formula ∃x θ has a coded derivation (the third condition). `con`
- **`RoadWeakBaseSklApp`** Finite objects: process, append and concatenated words, in every model of RCA₀ (section 8, third part). `sm_proc`
- **`RoadWeakBaseSklBase`** Finite objects: scripts and their base letters, in every model of RCA₀ (section 8, first part). `oc_proc`
- **`RoadWeakBaseSklSkel`** Finite objects: skeletons and renaming, in every model of RCA₀ (section 8, second part). `oc_rd`
- **`RoadWeakBaseSklWord`** Finite objects: the words of notations and of sums, in every model of RCA₀ (section 8, fourth part). `cf_join`
- **`RoadWeakBaseSocKrs`** The two forms of KT_ℓ(3) as sentences, and RCA₀ derives that they are equivalent.
- **`RoadWeakBaseSocKru`** Kruskal's theorem with labels, for the printed embedding and for the one of the remark. `wqo_mk`
- **`RoadWeakBaseSocSrc`** Legal sources and canonical codes, as sentences that RCA₀ derives. `src_code_prv`
- **`RoadWeakBaseSocTree`** The rows determine the tree, covering, and descent from covering, as sentences. `treeSent`
- **`RoadWeakBaseSoundPath`** + The system PAT: the reduction along false formulas, in every model of RCA₀. `safe_desc`
- **`RoadWeakBaseSoundSen`** + The finite form of the tree theorem gives the truth of the existential formulas derivable in PAT; derivations in RCA₀. `ftc_sound`
- **`RoadWeakBaseSoundVal`** + The system PAT: derivable existential formulas are true, in every model of RCA₀ with the finite form of the tree theorem. `fam`
- **`RoadWeakBaseSwapOrdName`** + The well-order that belongs to Kruskal's theorem for c, g, h, f, part 2: names for sets of terms over c, g, h, f. `quo_mem4`
- **`RoadWeakBaseSwapOrdNot`** + The well-order that belongs to Kruskal's theorem for c, g, h, f, part 1: the system M, and a map from it to terms, in every model of RCA₀. `Ms`
- **`RoadWeakBaseSwapOrdSen`** + The well-order that belongs to Kruskal's theorem for c, g, h, f, part 4: the sentences, and derivations in RCA₀. `moSent`
- **`RoadWeakBaseSwapOrdVal`** + The well-order that belongs to Kruskal's theorem for c, g, h, f, part 3: the values of the names, in the system M. `V_quo4`
- **`RoadWeakBaseSynClos`** Closed sets, data and copies as formulas.
- **`RoadWeakBaseSynDef`** The language of second-order arithmetic, and RCA₀ as a set of sentences. `RCA`
- **`RoadWeakBaseSynExt`** A readable layer over the language, and its translation. `sat_tr`
- **`RoadWeakBaseSynLevel`** The level of closed sets, for names, as one sentence that is true in every model of RCA₀. `level_sentence`
- **`RoadWeakBaseSynMain`** Least and minimal copies as sentences; ACA₀ and BΣ⁰₂. `clos_sentence`
- **`RoadWeakBaseSynPar`** `Sig0` is the class of the bounded formulas with parameters. `sig0_iff`
- **`RoadWeakBaseSynWo`** "N(X) is a well-order for every well-order X" as a sentence, equivalent to ACA₀ over RCA₀. `aca_range`
- **`RoadWeakBaseTapLegal`** Finite objects: what the parser returns is legal; canonical codes, in every model of RCA₀ (sections 2 "Codes", 8 "Legality"). `prs_leg`
- **`RoadWeakBaseTapParse`** Finite objects: the parser, in every model of RCA₀ (section 2 "Parser", section 3, items 5 and 9 of the paper proof). `fn_prs`
- **`RoadWeakBaseTapRow`** Finite objects: tapes, renamings, bases, rows and print, in every model of RCA₀ (sections 2 and 3 of the paper proof). `wr`
- **`RoadWeakBaseTapStdParse`** Finite objects: on ℕ the coded parser is the parser of the library, and the canonical codes are the type `QiCode`. `prs_std`
- **`RoadWeakBaseTapStdRow`** Finite objects: on ℕ the coded rows and the coded print are those of the library. `RR_std`
- **`RoadWeakBaseTapText`** The tape side of the finite proof as written in the paper text, compared with the library (standard numbers only). `parse_t`
- **`RoadWeakBaseTibCAca`** + The strength of the finite statement, with ACA₀. `strength`
- **`RoadWeakBaseTibCCod`** + Codes of formulas in the system S + TI along canonical codes. `dv_of_sox`
- **`RoadWeakBaseTibCCode`** + The system S + TI along canonical codes: sizes of codes, in every model of RCA₀.
- **`RoadWeakBaseTibCDesc`** + The system S + TI along canonical codes: the sizes of the heights, in every model of RCA₀. `tid_src`
- **`RoadWeakBaseTibCDv`** + The system S + TI along canonical codes: rules for its derivations. `dv_iff`
- **`RoadWeakBaseTibCEmb`** + S is a part of S + TI along canonical codes. `der_emb`
- **`RoadWeakBaseTibCGod`** + ACA₀ with "no sequence of codes below c descends" for each fixed code c does not derive the finite statement. `ndx_nat`
- **`RoadWeakBaseTibCNd`** + "no sequence of codes below c descends" in the system S + TI along canonical codes. `ltF`
- **`RoadWeakBaseTibCPath`** + The system S + TI along canonical codes: the reduction along false formulas, in every model of RCA₀. `safe_desc`
- **`RoadWeakBaseTibCRfn`** + The finite statement gives 1-consistency of S with "the codes below c are a well-order" for each c. `tp_true`
- **`RoadWeakBaseTibCTree`** + The system S + TI along canonical codes: the size of the trees in the reduction, in every model of RCA₀. `step_wgT`
- **`RoadWeakBaseTibCVal`** + The system S + TI along canonical codes: sets of false formulas. `dv_true`
- **`RoadWeakBaseTibCode`** + The system S + TI: bounds for the values of terms, set terms and formulas, in every model of RCA₀. `ev_leS`
- **`RoadWeakBaseTibDesc`** + The system S + TI: finite descents of notations below φ(1,0,0,0), in every model of RCA₀. `lv_tO`
- **`RoadWeakBaseTibMain`** + The system S + TI: the finite forms are not derivable in `TIx`, and they give the truth of derivable existential formulas. `tix_finite`
- **`RoadWeakBaseTibPath`** + The system S + TI: the reduction along false formulas, in every model of RCA₀. `safe_desc`
- **`RoadWeakBaseTibSAll`** + The finite forms, for the theory whose axioms speak of the canonical codes only. `tdx_finite`
- **`RoadWeakBaseTibSCode`** + The system S + TI along canonical codes, with clauses for the order: sizes of codes, in every model of RCA₀.
- **`RoadWeakBaseTibSDesc`** + The system S + TI along canonical codes, with clauses for the order: the sizes of the heights, in every model of RCA₀. `lz_le`
- **`RoadWeakBaseTibSPath`** + The system S + TI along canonical codes, with clauses for the order: the reduction along false formulas, in every model of RCA₀. `safe_desc`
- **`RoadWeakBaseTibSSen`** + ACA₀ with transfinite induction for all formulas along each fixed canonical code does not derive the finite forms. `ftm_tc_prv`
- **`RoadWeakBaseTibSTree`** + The system S + TI along canonical codes, with clauses for the order: the weights of the trees, in every model of RCA₀. `step_wgT`
- **`RoadWeakBaseTibSen`** + The system S + TI: the finite forms imply `tiSent` and `utSent`, derived in RCA₀. `ftm_ti_prv`
- **`RoadWeakBaseTibTree`** + The system S + TI: the size of the trees in the reduction, in every model of RCA₀. `step_wgT`
- **`RoadWeakBaseTibVal`** + The system S + TI: derivable existential formulas are true, in every model of RCA₀ with the finite form of Kruskal's theorem. `fam`
- **`RoadWeakBaseUnpSetCode`** + Codes of formulas with set variables, in the system S. `gC_ar`
- **`RoadWeakBaseUnpSetDrv`** + What ACA₀ with induction for all formulas derives, S derives on codes. `dv_of_drv`
- **`RoadWeakBaseUnpSetEmb`** + PAT is a part of S. `der_emb`
- **`RoadWeakBaseUnpSetMain`** + ACA₀ with induction for all formulas does not derive the finite forms. `tru_Bs`
- **`RoadWeakBaseUnpSetPi`** + The derivations of the systems with set variables as ∃x θ, and their consistency without quantifiers over sets. `sDer`
- **`RoadWeakBaseUnpSetUCal`** + Working in the usual second-order arithmetic on codes, in every model of RCA₀. `add_cg`
- **`RoadWeakBaseUnpSetUCon`** + ACA₀ with induction for all formulas does not derive the consistency of the usual coded second-order arithmetic. `u2_s_prv`
- **`RoadWeakBaseUnpSetUMain`** + Derivations of the system S with set terms go into the usual second-order arithmetic on codes, in every model of RCA₀. `der_hv`
- **`RoadWeakBaseUnpSetURev`** + The formulas of the system S with set terms, written without set terms, in every model of RCA₀. `un_ng`
- **`RoadWeakBaseUnpSetURpl`** + A set variable in place of a set term, in the usual system on codes, in every model of RCA₀. `rpl_all`
- **`RoadWeakBaseUnpTcCod`** + Below each fixed canonical code no sequence of codes descends in TCx; that no sequence of canonical codes descends TCx does not derive. `tcx_code`
- **`RoadWeakBaseUnpTcCode`** + Codes of formulas with set variables in the system S + TI, and what SOx derives. `cG_emb`
- **`RoadWeakBaseUnpTcEach`** + Each fixed part of the sums is well-ordered in TCx, all of them together are not. `tcx_each`
- **`RoadWeakBaseUnpTcMain`** + Transfinite induction up to each fixed sum of the comparator does not give the well-order of the canonical codes. `dv_ti`
- **`RoadWeakBaseUnpTcOrd`** + The formula for ≺ and the function symbol χ of S + TI. `cl_inst`
- **`RoadWeakBaseUnpTcPi`** + The system S + TI: its derivations as ∃x θ, and its consistency without quantifiers over sets. `pVn`
- **`RoadWeakBaseUnpTcThy`** + ACA₀ with induction for all formulas and transfinite induction up to each sum of the comparator. `TCx`
- **`RoadWeakBaseUnpTiCode`** + Codes of formulas with set variables in the system S + TI, and what SOx derives. `cG_emb`
- **`RoadWeakBaseUnpTiEach`** + Each fixed part of the notations is well-ordered in TIx, all of them together are not. `tix_each`
- **`RoadWeakBaseUnpTiEmb`** + S is a part of S + TI. `der_emb`
- **`RoadWeakBaseUnpTiMain`** + Transfinite induction along each fixed notation below φ(1,0,0,0) does not give the well-order of all of them. `dv_ti`
- **`RoadWeakBaseUnpTiOrd`** + The formula for ≺ and the function symbol χ of S + TI. `cl_inst`
- **`RoadWeakBaseUnpTiPi`** + The system S + TI: its derivations as ∃x θ, and its consistency without quantifiers over sets. `pLt`
- **`RoadWeakBaseUnpTiThy`** + ACA₀ with induction for all formulas and transfinite induction along each notation below φ(1,0,0,0). `TIx`
- **`RoadWeakBaseUnprovCode`** + The formulas of `Fml` as codes of the system PAT. `cF`
- **`RoadWeakBaseUnprovCond`** + What is missing for "Peano arithmetic does not derive the finite form". `Cond.second`
- **`RoadWeakBaseUnprovCons`** + Peano arithmetic as a set of sentences, and what RCA₀ derives about numbers. `PAx`
- **`RoadWeakBaseUnprovDrv`** + What `PAx` derives, PAT derives on codes, in every model of RCA₀ (condition D1). `leib`
- **`RoadWeakBaseUnprovFix`** + Provability predicates and the fixed point, for any coding by numbers. `diag`
- **`RoadWeakBaseUnprovGen`** + `Gen` holds: what is true in all models of RCA₀ is derivable in PAT, on codes. `gen`
- **`RoadWeakBaseUnprovNum`** + The codes of formulas are standard numbers. `L_cN`
- **`RoadWeakBaseUnprovPaCal`** + Working in the usual coded Peano arithmetic, in every model of RCA₀. `ind_a`
- **`RoadWeakBaseUnprovPaCon`** + The consistency of the usual coded Peano arithmetic is derivable neither in Peano arithmetic nor in ACA₀. `pa_pat_prv`
- **`RoadWeakBaseUnprovPaRev`** + Derivations of PAT go into the usual coded Peano arithmetic, in every model of RCA₀. `ds_el`
- **`RoadWeakBaseUnprovPat`** + The provability predicate for PAT, and its conditions. `tru_Bp`
- **`RoadWeakBaseUnprovPax`** + Peano arithmetic and ACA₀ do not derive the finite forms. `pax_pat`
- **`RoadWeakBaseUnprovRest`** + Not derivable in ACA₀, derivable in Π¹₁-CA₀. `between`
- **`RoadWeakBaseUrdCode`** Unique reading, part 6: print(p) is a canonical code, for every legal source p of every model of RCA₀. `parse_value`
- **`RoadWeakBaseUrdList`** Unique reading, part 1: lists, rows and their first entries, in every model of RCA₀.
- **`RoadWeakBaseUrdParse`** Unique reading, part 5: the parser reads each tape R_k(p), and returns a source with the same rows, in every model of RCA₀ (Theorem A, section 6 of the proof). `DD_sound`
- **`RoadWeakBaseUrdRead`** Unique reading, part 4: legal sources with the same rows have the same value, in every model of RCA₀ (sections 1 to 5 of the proof). `unique_reading`
- **`RoadWeakBaseUrdRow`** Unique reading, part 2: the first entries in the rows of a source, in every model of RCA₀ (section 1 of the proof). `fr_RR`
- **`RoadWeakBaseUrdSum`** Unique reading, part 3: the sum of a word depends only on its links and on the values that its letters name (U.7), in every model of RCA₀. `sum_eq`
- **`RoadWeakBaseWoBackIff`** + Over RCA₀ the well-order of the canonical codes is a case of Kruskal's theorem. `gf_nd_iff_prv`
- **`RoadWeakBaseWoBackName`** + From the canonical codes back to Kruskal's theorem, part 2: names for sets of terms. `quo_mem`
- **`RoadWeakBaseWoBackOrd`** + From the canonical codes back to Kruskal's theorem, part 1: insertion into sums, and the raise on expressions. `ins_cmp`
- **`RoadWeakBaseWoBackSen`** + From the canonical codes back to Kruskal's theorem, part 4: the derivation in RCA₀. `nd_good_tgf`
- **`RoadWeakBaseWoBackVal`** + From the canonical codes back to Kruskal's theorem, part 3: the values of the names. `V_quo`
- **`RoadWeakBaseWoKruskalMap`** + Kruskal's theorem for one constant and symbols with 1 and 3 places gives the well-order of the canonical codes, part 1: a map from expressions to terms, in every model of RCA₀. `QQ_refl`
- **`RoadWeakBaseWoKruskalSen`** + Kruskal's theorem for one constant and symbols with 1 and 3 places gives the well-order of the canonical codes, part 2: the sentences, and derivations in RCA₀. `gf_nd_prv`

### 5.8 Mixed (55)

- **`RoadMixedCostChain`** MIXED, COST 1: the sum written by a word is not longer than the word. `Pay.process`
- **`RoadMixedCostCompare`** MIXED, COST 3: the comparison makes at most quadratically many calls. `nE_le`
- **`RoadMixedCostParse`** MIXED, COST 5: the parser is only called on segments of the tape. `move_local`
- **`RoadMixedCostScript`** MIXED, COST 4: the script of a word can be exponentially large.
- **`RoadMixedCostShare`** MIXED, COST 6: with equal parts shared the script of a word is small. `read_ac`
- **`RoadMixedCostSize`** MIXED, COST 2: the canonical tape is never longer. `el_expr`
- **`RoadMixedDseCharts`** Charts of tapes: do they determine their points, and which points do they reach. `raise_top`
- **`RoadMixedDseClo`** Closed sets of critical names: the definition, and what holds without work. `Clo.copy`
- **`RoadMixedDseDia`** Complete row diagrams, with no closure. `dia_types`
- **`RoadMixedDsePts`** Charts on arbitrary points of an embedding algebra.
- **`RoadMixedDseTab`** Rows on critical names below 8, by kernel reduction.
- **`RoadMixedFastEval`** MIXED, FAST 4: evaluation of words without copies of the exponents.
- **`RoadMixedFastExpr`** MIXED, FAST 5: from a source to its expression.
- **`RoadMixedFastParse`** MIXED, FAST 3: a parser with a table and a counter.
- **`RoadMixedFastRows`** MIXED, FAST 1: where a payload ends. `rows_clean`
- **`RoadMixedFastTape`** MIXED, FAST 6: canonical tapes and comparison of tapes in polynomial time.
- **`RoadMixedFastWord`** MIXED, FAST 2: the parser without a search for lengths. `wordD`
- **`RoadMixedItc`** Copies of tapes among critical names, along iterations. `copy_iff`
- **`RoadMixedLeastSeven`** + The seed: place 7 of a least chart, given place 6. `seven_iff`
- **`RoadMixedLeastSix`** + The shortest Mixed tape, and the first address of a least chart that is not known. `shortest_iff` *(two statements first written in a draft by Gemini, the proofs are separate)*
- **`RoadMixedMinimaAnchor`** Anchor 2: every triple from 2 through a middle at least 4 ends at or above 256.
- **`RoadMixedMinimaLeftover`** Every chart of the stem ends at 256 or above.
- **`RoadMixedMinimaParser`** Least charts of recognized Mixed tapes: the first five addresses.
- **`RoadMixedMinimaResidualColumns`** Addresses 5 onward of the gain limit: lower bounds from Dougherty's columns. `Chain.count`
- **`RoadMixedMinimaStem`** The first five addresses of every tape built on the Mixed stem.
- **`RoadMixedPage`** Theorems for the page on Mixed. `mixed_named` *(some theorems copied from lane files by Astra)*
- **`RoadMixedRecogCan`** Recognized Mixed tapes, part 13: on canonical tapes F* is the old forest. `ct_cM`
- **`RoadMixedRecogForest`** Recognized Mixed tapes, part 2: forests with marked exponent items, and the comparison of sums. `iv_le`
- **`RoadMixedRecogMain`** Recognized Mixed tapes, part 12: F* is read from the rows of the tape. `readS_tp`
- **`RoadMixedRecogMap`** Recognized Mixed tapes, part 6: maps of rows with exponent items are maps of forests. `maps_iff`
- **`RoadMixedRecogNot`** The kept rows of a recognized Mixed tape do not fix its value. `same_read`
- **`RoadMixedRecogProg`** Recognized Mixed tapes, part 7: a program for maps with exponent items. `remS_iff`
- **`RoadMixedRecogRead`** Recognized Mixed tapes, part 9: the forest F* read from the rows of a tape. `asm_eq`
- **`RoadMixedRecogRows`** Recognized Mixed tapes, part 10: the rows of a legal source, described by label, named place and first entry. `rows_cr`
- **`RoadMixedRecogRun`** Recognized Mixed tapes, part 11: the machine of the reader on the described rows. `run_cr`
- **`RoadMixedRecogTape`** Recognized Mixed tapes, part 8: the theorems on tapes. `not_less`
- **`RoadMixedRecogThmA`** Recognized Mixed tapes, part 4: the forest of a source, and Theorem A on forests. `le_of_inc`
- **`RoadMixedRecogValue`** Recognized Mixed tapes, part 3: the values of sources as ordinals, only through their order. `ph_read`
- **`RoadMixedRecogWord`** Recognized Mixed tapes, part 1: the word of a piece as a term in which each event occurs once. `dv_read`
- **`RoadMixedRecogWqo`** Recognized Mixed tapes, part 5: Theorem B on forests. `inc_of_gap`
- **`RoadMixedRowsCopy`** Covering of canonical Mixed tapes by a map of row positions, part 8: the rows of a canonical source are the described ones.
- **`RoadMixedRowsDef`** Covering of canonical Mixed tapes by a map of row positions, part 1: the definition. `Sec`
- **`RoadMixedRowsForest`** Covering of canonical Mixed tapes by a map of row positions, part 2: labelled ordered forests.
- **`RoadMixedRowsKruskal`** Covering of canonical Mixed tapes by a map of row positions, part 4: Theorem 2 on forests. `inc_of_emb`
- **`RoadMixedRowsLabel`** Covering of canonical Mixed tapes by a map of row positions, part 7: the labels of the described rows are the ones that the reader finds. `ok_ct`
- **`RoadMixedRowsMain`** Covering of canonical Mixed tapes by a map of row positions, part 9: the theorems for the canonical codes. `read_code`
- **`RoadMixedRowsMap`** Covering of canonical Mixed tapes by a map of row positions, part 5: maps of positions are maps of forests. `map_iff`
- **`RoadMixedRowsProg`** Covering of canonical Mixed tapes by a map of row positions, part 10: a program. `rem_iff`
- **`RoadMixedRowsRun`** Covering of canonical Mixed tapes by a map of row positions, part 6: Lemma S, the reader on described rows. `run_ct`
- **`RoadMixedRowsValue`** Covering of canonical Mixed tapes by a map of row positions, part 3: the forest of an expression, and Theorem 1 on forests. `le_of_inc`
- **`RoadMixedSeedCriterion`** + The seed: places 8 to 10, and when it has a least chart. `least_iff_all`
- **`RoadMixedSetBeg`** Mixed sets, part 4: beginnings, and why no condition place by place describes the Mixed sets. `beginning`
- **`RoadMixedSetDef`** Mixed sets, part 2: the definition, and what it depends on. `mixedSet_same`
- **`RoadMixedSetFit`** Mixed sets, part 3: a chart does not show its tape. `outside`
- **`RoadMixedSetLink`** Mixed sets, part 1: rows that follow from rows. `link`

### 5.9 Other rows of the roadmap (218)

- **`RoadCarlsonDef`** + Carlson's Definition 5.3 (*Patterns of resemblance of order 2*, 2009). `Covers`
- **`RoadCarlsonElem`** + The elementary relations satisfy Carlson's Definition 5.3. `inf₁_of_row`
- **`RoadChainsTwo`** + Chains cover every pattern with addition. `chain_cov`
- **`RoadClosureETwoPins`** + One row of E with two fixed low pins. `two_wall`
- **`RoadClosureEWalls`** + From one wall of E to a larger one. `wall_add`
- **`RoadClosureICofinal`** + Cuts cofinal below S: a changed row is one row with a single high point, the same for all late copies.
- **`RoadClosureICore`** + A failure of `S = K` with a last cut and `S` a positive core: one gained row. `last_cut_row` *(uses theorems by Dot and Gemini)*
- **`RoadClosureIHead`** + Class I: a failure of `S = K` always shows at a head that is a positive core in [a, S). `eq_iff_core_heads_kept` *(uses theorems by Dot and Gemini)*
- **`RoadCompens`** + The two halves of the compensation conjecture.
- **`RoadCompensOne`** + Order one with addition ends at `1^∞`.
- **`RoadCompensOneBridge`** + Corollary 5.1 of Wilken's *Assignment* without hypotheses, and the record `Wilken2007SkolemBridge`. `inCore_iff`
- **`RoadCompensOneCover`** + Coverings and the order of the values. `wf_step`
- **`RoadCompensOneMin`** + Order one with addition: least finite sets. `copy`
- **`RoadCompensOnePlain`** + Order 1 with addition ends at 1^∞: the statements from the ground up.
- **`RoadCompensOnePlainProof`** + The plain statements on order 1 with addition: proofs.
- **`RoadCompensOneSums`** + Sums of principal ordinals and maps given on the principal ordinals.
- **`RoadCompensOneTheta`** + The values `nn j b s` in Wilken's functions. `nn_lt_of_lt`
- **`RoadCompensOneValue`** + The values keep the order. `no_gap`
- **`RoadCompensOneWorld`** + The value of an ordinal by the value of its reach.
- **`RoadCoreGenBack`** + From reflection of templates to reflection in a set of ordinals.
- **`RoadCoreGenComp`** + The program computes the generated orders.
- **`RoadCoreGenConv`** + On unions of least sets reflection gives back the relations.
- **`RoadCoreGenCore`** + The core of order 2 with addition, from Carlson's generated orders. `core_generated`
- **`RoadCoreGenInit`** + Generated sets are initial segments of the core.
- **`RoadCoreGenLeast`** + The least copy of a free extension.
- **`RoadCoreGenList`** + Ordinals as sums of lists of indecomposables.
- **`RoadCoreGenProg`** + Carlson's generating rules as a program on finite data.
- **`RoadCoreGenRef`** + From reflection in a set of ordinals to reflection of templates.
- **`RoadCoreGenRel`** + Reflection inside a set of ordinals, and the comparison of two reflecting sets.
- **`RoadCoreGenStart`** + The start for the assembly. `univ_ref`
- **`RoadCoreTwoPlain`** + The core of R₂ with addition from Carlson's generating rules: definitions and statements from the ground up.
- **`RoadCoreTwoPlainCount`** + The program's points are well-ordered: the short way, for the count.
- **`RoadCoreTwoPlainProg`** + The program gives a generation.
- **`RoadCoreTwoPlainProof`** + The plain statements on the core of R₂ with addition: proofs.
- **`RoadCoreTwoPlainRec`** + The program is primitive recursive.
- **`RoadCoreTwoPlainRef`** + The generations of `RoadCoreTwoPlain`: the laws hold and all relations reflect.
- **`RoadCoreTwoPlainSeq`** + Sequences of insertions, with arbitrary names for the new points.
- **`RoadDisplayLongChart`** + Finite charts with long extensions give displays of every finite size. `available_of_longCharts`
- **`RoadDisplayWeak`** + What the rank of a whole width needs: weak displays, long lists, certificates; at width four only reflection is left. `ranked_of_weak`, `weak_four`
- **`RoadDisplayWidth`** + One display with n+1 points gives a rank to every valid tape of width at most n; the converse question. `ranked_of_display`, `Converse`
- **`RoadELeast`** Parameter closure of `E` through least realizations: what the route needs, and where the second hypothesis can fail. `core_iff_low`
- **`RoadEmptyHypotheses`** + Two records that theorems of ours take as hypotheses have no instance, for reasons of statement: * `sec5_empty`: `Sec5CoreInterface R G` (Carlson 2001, section 5) is contradictory for all `R` and `G`. `sec5_empty`
- **`RoadFiniteProofAudNota`** FINITE PROOF: arithmetic of the notations below ε₀ by induction on notations.
- **`RoadFiniteProofAudOrder`** FINITE PROOF: the canonical order is a strict linear order, without ranks.
- **`RoadFiniteProofAudScope`** FINITE PROOF: the chain in Lean without tape ranks.
- **`RoadFiniteProofCmpFacts`** FINITE PROOF, comparator facts through ranks.
- **`RoadFiniteProofOrder`** FINITE PROOF (Part 1): Purely syntactic, `Ordinal`-free order core. *(by agy; does not compile, nothing may import it)*
- **`RoadFiniteProofReduce`** FINITE PROOF: the two reductions as explicit maps of sequences.
- **`RoadFiniteProofSec`** FINITE PROOF, second reading: recursive predicates, and a fold in place of a nested recursion. `ex`
- **`RoadFiniteProofUpChain`** FINITE PROOF, upper bound: the covering of recognized tapes is a pullback of the tree embedding.
- **`RoadFiniteProofUpType`** FINITE PROOF, lower end: the order type of the canonical order is above ε₀.
- **`RoadFreeExtChain`** + Lemma 2, unions of models, and chains of models in a class.
- **`RoadFreeExtClass`** + The class of extensions, agreement, and the limit N_i (section 2.4).
- **`RoadFreeExtCover`** + Coverings of an insertion; the template of a finite set; reflection.
- **`RoadFreeExtLaws`** + Models over a linear order of indecomposables, templates, and insertions.
- **`RoadFreeExtMain`** + Chains of order 2: the main theorem.
- **`RoadFreeExtModel`** + Models on ordinals: certificates, Lemma 3, and the extension by a legal template.
- **`RoadFreeExtMove`** + The free extension as an explicit order: moves and stages.
- **`RoadFreeExtReal`** + Upward reflection from N, legal templates, and Lemma 1.
- **`RoadFreeExtRefl`** + The free extension reflects: pairs of new points, and pairs from N upwards.
- **`RoadFreeExtStart`** + The start of a free extension: a template above all of N.
- **`RoadFreeExtTools`** + Fair lists, sums over ordinals, restrictions, isomorphic copies.
- **`RoadFreeExtTop`** + A new good point on top of a model.
- **`RoadFreeExtUniv`** + Lemma 1, first half: coverings extend over the free extension.
- **`RoadIblpCall`** + Rule M: the tape's own scan, the cut of the diagram, and one covered call (`cover_M`).
- **`RoadIblpCopy`** + Lemma 4 of `iblp-trial/HAND.md`: the bare copy of a covered tape is covered by the bare copy.
- **`RoadIblpCover`** + The covering of a tape by a diagram, and Lemma 7 of `iblp-trial/HAND.md` as a whole: if the bare copies are covered, with ladders, then so are the completed ones (`cover_scan`).
- **`RoadIblpD`** + Every tape covers itself; the tape D.
- **`RoadIblpDiagram`** + Diagrams of the iBLP system and their operation, own definitions from the published text (`way_before_native`).
- **`RoadIblpFacts`** + The outside facts, as hypotheses in our own words, and what they give at every stage of a scan. `Facts`
- **`RoadIblpFive`** + The covered five-row tapes of `zfc-iblp`, section 4: a decidable form of the covering, and the 37 tapes that were on the list without a theorem. `five_ranked`
- **`RoadIblpHeight`** + Qi's rank of a covered tape is at most the height of the covering diagram under iBLP steps (`rank_le_height`), and smaller if the tape begins with M or a deletion (`rank_lt_height`).
- **`RoadIblpLadder`** + One row of a ladder under both completions: the core of Lemma 7 of `iblp-trial/HAND.md`.
- **`RoadIblpLimit`** + The limit rule (Lemma 8 of `iblp-trial/HAND.md`): repeated copies by a control row {a, n} of step 1.
- **`RoadIblpMarks`** + The new pairs of a completion by marks: the j-th point of the record of a mark b is paired with b+j (`markC_new_pair`).
- **`RoadIblpNative`** + The native completion of a row: every old pair stays a pair of every member of the family, and the new pairs.
- **`RoadIblpOrder`** + Lemma 6 of `iblp-trial/HAND.md`: completing from the last row to the first (`Fd`) gives the same as completing from the first to the last (`Gw`, `scanG nativeT`).
- **`RoadIblpRank`** + The three kinds of calls together, and the end of every run. `covered_acc`
- **`RoadIblpRaw`** + Raw tapes as diagrams without marks: rows, validity, and the bare copy.
- **`RoadIblpRows`** + Rows of iBLP diagrams as finite sets of points, own definitions (from the published text, `sources/qi-repo-definitions-of-iblp.txt`).
- **`RoadIblpRuleE`** + The limit rule of raw tapes is `callE`, and the end: from the outside facts, every valid, settled, covered raw tape has a rank. `covered_ranked`
- **`RoadIblpRuleM`** + Rule M of raw tapes is `callM`; settled tapes stay settled.
- **`RoadIblpRungs`** + Ladders: after both completions of all rows a ladder is again a ladder (`Ladder.final`).
- **`RoadIblpScan`** + What the completion of a whole diagram does: the scan written as one statement on places (`Done`).
- **`RoadIblpWays`** + Tools for the ladder lemma: renamed rows, ways, what `between` contains, and all pairs of a member of the family of a medium row.
- **`RoadMatrixBridge`** + Bashicu matrices: number form and parent form. `form_expand`
- **`RoadMatrixCovers`** + Covers of matrices in parent form, and calls. `expansionsEnd_of_callsEnd`
- **`RoadMatrixTapeTypes`** + The ranks of the matrix tapes and the order types of the standard matrices. `rankWitness_type`
- **`RoadOneMeasureBelow`** + One measure: all short levels below θ, if some κ₀ < θ has a long measure. `clubs_in`
- **`RoadOneMeasureBelowMap`** + Below a long measure on θ: the next cardinal of κ in L[V] is below θ. `plus_lt`
- **`RoadOneMeasureInside`** + One measure: a short first level on κ < κ' that lies in L[V']. `crit_tail`
- **`RoadOneMeasureInsideName`** + The order of the names of an iterate, inside L[V']. `rel_iff`
- **`RoadOneMeasureInsideRec`** + Recursion along the ordinals inside L[V]. `rec_mem`
- **`RoadOneMeasureInsideTruth`** + The product measures of a level as one recursion along ω. `tr_iff`
- **`RoadOneMeasureInsideTuple`** + Tuples of ordinals below κ with increasing indices, as one set. `tp_set`
- **`RoadOneMeasureNormalShort`** + One measure: a short first level on κ < κ', V normal up to κ⁺ of L[V]. `wf_all`
- **`RoadOneMeasureNormalShortCol`** + The collapse of a set of L[V] is in L[V]. `collapse_mem`
- **`RoadOneMeasureNormalShortRest`** + One measure: short levels that `short_normal` does not cover. `short_not_long`
- **`RoadOneMeasureShort`** + One measure: a short first level on κ < κ', compared without moving the second level. `agree_iff_stationary`
- **`RoadOneMeasureShortClub`** + One measure: a short first level on κ < κ', if a club of critical points is in L[V']. `club_large`
- **`RoadOrderThreePlain`** + Patterns of resemblance of order 3: definitions and statements from the ground up.
- **`RoadOrderThreePlainBase`** + The plain relations ≤ₖ are those of the project.
- **`RoadOrderThreePlainProof`** + The plain statements on walls, on the core and on the law; `orderThree`.
- **`RoadOrderThreePlainSets`** + The plain statements on patterns and on finite sets of ordinals: proofs.
- **`RoadPatMatAddChain`** + Chains and the core of the additive patterns, for every reading of "core".
- **`RoadPatMatAddCore`** + Standard matrices with n+1 rows and the core of the additive patterns of order n.
- **`RoadPatMatAddDiag`** + Reflection of finite diagrams with addition. `dg_one`
- **`RoadPatMatAddF4`** + The bad root in earlier copies. `copy_first`
- **`RoadPatMatAddGen`** + All pure patterns of order n+1 in the structure of order n with addition. `av_mem`
- **`RoadPatMatAddMono`** + The least last value with addition does not follow the pure value.
- **`RoadPatMatAddOne`** + Order one with addition reaches `1^∞`. `lower_one`
- **`RoadPatMatAddRefl`** + Copies of finite sets with the relations between sums.
- **`RoadPatMatAddStep`** + Additive patterns: the step.
- **`RoadPatMatAddSum`** + Last terms, leading terms, and the relations between sums. `T_shift`
- **`RoadPatMatAddSup`** + The matrices (0…0)(1…1)…(k…k) lie above all patterns.
- **`RoadPatMatAddTop`** + Copies below the target of a row `k ≥ 2`, with relations to the target.
- **`RoadPatMatAddTwo`** + Order two with addition is longer than the first part of pure order three. `below_H`
- **`RoadPatMatAnc`** + Patterns and Bashicu matrices: the ancestors of a column. `Anc.of_prev`
- **`RoadPatMatCopy`** + Patterns and Bashicu matrices: the ancestors after an expansion. `copy_within`
- **`RoadPatMatCov`** + Patterns and Bashicu matrices: covering of matrices. `covOrd_iff`
- **`RoadPatMatCovFin`** + A covered standard matrix is not larger, for two rows, by finite combinatorics. `cnt_std`
- **`RoadPatMatCovTwo`** + Patterns with two relations: words of types, and the gap lemma. `chain_lemma`
- **`RoadPatMatCovVal`** + Patterns and Bashicu matrices: a covered standard matrix is not larger, by the values. `covOrd`
- **`RoadPatMatCovWqo`** + The well-order of the standard matrices with two rows, from Carlson's theorem on patterns of order 2. `no_descent`
- **`RoadPatMatDef`** + Bashicu matrices with N rows: the definitions. `root`
- **`RoadPatMatGap`** + From N = 2 on, the standard matrices do not have all values of patterns. `gap_low`
- **`RoadPatMatHun`** + Hunter's standard Bashicu matrices, with any number of rows, and those with at most N rows. `Hun`
- **`RoadPatMatHunRow`** + Bashicu matrices: zero rows at the bottom do not matter. `ent`
- **`RoadPatMatHunWo`** + Hunter's standard Bashicu matrices: the well-order and its parts by rows. `type_hun`
- **`RoadPatMatRefl`** + Finite reflection with the relations to the target.
- **`RoadPatMatStd`** + Patterns and Bashicu matrices: the order of the standard matrices. `expand_zero`
- **`RoadPatMatVal`** + The patterns of resemblance of order N reach the Bashicu matrices with N rows. `cov_expand`
- **`RoadPatOrdNotCN`** + The rules D, W, R, T, T⁺ as derivations, and "C_N is false for every N ≥ 3". `derives_iff_covered`
- **`RoadPatOrdTrans`** + Transfer of copies to the target.
- **`RoadRankAChain`** One limit row closes any copy chain of sound tail changes.
- **`RoadRankADiagonal`** RANK (a): the Mixed height `H` is attained, so `R ≠ H`.
- **`RoadRankAboveStarts`** + One tape above all starters. `floor_rank`
- **`RoadRankBDecide`** RANK (b): the display calibration is a question about row width. `calibrated_iff`
- **`RoadRankBNarrow`** Narrow tapes lie below the first point of every display.
- **`RoadRankCForest`** RANK (c): the forest law. `forest_sound`
- **`RoadRankCIterate`** The forest law as one hierarchy indexed by ordinals.
- **`RoadRankCSix`** RANK (W) at row length 6: what the forest law yields. `tower_on`
- **`RoadRankFiveRows`** + Tapes with five rows, all of length at most five: some that have a rank. `seat_one`
- **`RoadRankLinkFrame`** + A frame for units "pair, then rows that aim at this pair". `good_pair`
- **`RoadRankLinkFrameGrow`** + The call of a pair row over a root block and any tail. `grow_tail`
- **`RoadRankLinkFrameLink`** + The tape `link` has a rank. `link_ranked`
- **`RoadRankLinkFrameStart`** + From nested sites to the start. `units_ranked`
- **`RoadRankThreeLeft`** + The three open tapes over S(2,3,4,5). `three_ranked`
- **`RoadRankThreeLeftDouble`** + Doubling at width 5. `double`
- **`RoadRankTopEntries`** + S(2,3,4,5)(2,3,4,5,6) has a rank. `five_starts`
- **`RoadRankTopEntriesPlace`** + Places that also keep the history up to the root block. `face_no_copy`
- **`RoadRecoverApply`** RECOVER: application does not change the finite patterns of a mover. `app_reflects`
- **`RoadRecoverApplyFactors`** RECOVER: the finite patterns of a mover are those of its reduced mover. `along_observes`
- **`RoadRecoverOne`** + RECOVER, one point: every two movers show the same patterns on one arbitrary point. `one_invariant`
- **`RoadRecoverPattern`** RECOVER: which generated actions show the same finite patterns. `named_invariant`
- **`RoadRecoverRank`** RECOVER at limit ranks: movers of two different ranks. `cross_rank`
- **`RoadRomegaBase`** + The plain relations of R_ω are those of the project.
- **`RoadRomegaPlain`** + All Bashicu matrices and the core of R_ω: definitions and statements from the ground up.
- **`RoadRomegaPlainProof`** + All Bashicu matrices and the core of R_ω: proofs.
- **`RoadRowCrossing`** + The first new relation of a minimal covering, in every pure `Rₙ`.
- **`RoadRulesGap`** + Sound rules do not generate initial segments, for orders n ≥ 3. `Sound`
- **`RoadStem256`** The triple 2 ↦ 4 ↦ 256.
- **`RoadStem256Base`** Rows of sixteen numerals from one saturated orbit.
- **`RoadStem256Levels`** The four base levels 0, 4, 8, 12 and the numeral 15.
- **`RoadStrength`** + Patterns of order N against matrices with N rows. `answer_eq_iff`
- **`RoadStrengthGap`** + How many values lie between two consecutive matrix values: one gap measured. `val_gA`
- **`RoadStrengthPlain`** + Bashicu matrices and the core of Rₙ with addition: definitions and statements from the ground up.
- **`RoadStrengthPlainMat`** + The matrices of `RoadStrengthPlain` are those of the project.
- **`RoadStrengthPlainProof`** + The plain statements on Bashicu matrices and the core of Rₙ with addition: proofs.
- **`RoadTwoEnd`** + The standard two-row matrices have type κ₂ = 1^∞. `type_two`
- **`RoadTwoStd`** + Which two-row matrices are standard: a sufficient condition. `step`
- **`RoadTwoTerm`** + Buchholz's terms as two-row matrices. `ok_encT`
- **`RoadWalls3CoreGap`** + For orders n ≥ 3 the core of pure Rₙ is not an initial segment. `Gap.copies`
- **`RoadWalls3CoverExact`** + In pure R₃ a minimal covering adds no relation, and every hard wall below the core is a value.
- **`RoadWalls3EpsLaw`** + The law for walls after an epsilon number; the converse need only be shown for limits of epsilon numbers. `converse_iff_limit_of_epsilons`
- **`RoadWalls3FirstRoof`** + What is left of `HardWallConverseN 3` after Dot's modules `DotWalls3Transfinite*`. `converse_iff_epsilon`
- **`RoadWalls3FirstRoofValue`** + The first new wall of order 3. `first_roof_value`
- **`RoadWalls3Law`** + The law for the walls of pure order 3, part 3. `law`
- **`RoadWalls3LawBase`** + The law for the walls of pure order 3, part 1: indices, patterns of finite sets, the context at a wall. `depth_exact`
- **`RoadWalls3LawBelow`** + The law for the walls of pure order 3, part 4: what it gives. `targets`
- **`RoadWalls3LawGap`** + The law for the walls of pure order 3, part 5: between two strongly critical numbers.
- **`RoadWalls3LawReach`** + The law for the walls of pure order 3, part 2: what the wall number `i` reaches at least. `reflect`
- **`RoadWalls3LevelsBase`** + Hard walls by Veblen levels, part 1: exponents, periods, points that are limits of periods. `Per`
- **`RoadWalls3LevelsFull`** + Hard walls by Veblen levels, part 5: the complete geometry of level `ζ`, and the next period. `level_rows`
- **`RoadWalls3LevelsGeo`** + Hard walls by Veblen levels, part 2: the points `Q + L ζ' + b`.
- **`RoadWalls3LevelsReal`** + Hard walls by Veblen levels, part 3: finite patterns that count second-row targets up to an ordinal. `Real.map`
- **`RoadWalls3LevelsStep`** + Hard walls by Veblen levels, part 4: from the levels below `ζ` to level `ζ`. `Geo.next`
- **`RoadWalls3Patterns`** + Order 3: a minimal covering of an abstract pattern is exact, and every pattern of order 3 occurs in pure R₃.
- **`RoadWalls3SecondLimit`** + The wall converse after the exact laws for the first limit of the Veblen functions and the finite steps after it (Dot). `converse_iff_phi`
- **`RoadWalls3Unique`** + Order 3: minimal coverings are unique.
- **`RoadWalls3UniqueCore`** + Consequences of the uniqueness of minimal coverings for order 3. `unique_three`
- **`RoadWalls3Values`** + Consequences of `minimal_exact` and `walls3` for the pure order R₃. `Exact.hardWall_iff`
- **`RoadWallsAddCore`** + Hard walls and the core, with addition. `value_iff`
- **`RoadWallsAddDef`** + Statements with `k` blocks of quantifiers over the ordinals below a point, with addition.
- **`RoadWallsAddGap`** + With addition, too, the core has a gap for orders n ≥ 3; so there are hard walls below it that are no values.
- **`RoadWallsAddHat`** + Coverings of finite sets with addition are given by their values on the indecomposable points.
- **`RoadWallsAddLaw`** + The hard walls of the structures with addition, in increasing order. `walls_enumerated`
- **`RoadWallsAddPat`** + Abstract patterns of orders 2 and 3 with addition: minimal coverings are exact.
- **`RoadWallsAddPatOccurs`** + Every pattern of order 2 or 3 with addition occurs.
- **`RoadWallsAddThree`** + In R₃ with addition a minimal covering adds no relation.
- **`RoadWallsAddTwo`** + With addition a minimal covering adds no relation of the rows one and two.
- **`RoadWallsAddUnique`** + With addition, too, minimal coverings are unique (orders 2 and 3).
- **`RoadWallsAddUniqueCore`** + Isominimal copies with addition, orders 2 and 3. `isoCopy_add`
- **`RoadWallsDef`** + Statements with `k` blocks of quantifiers over the ordinals below a point.
- **`RoadWilkenSvo`** Agreement at all indices below the small Veblen ordinal.
- **`RoadWilkenSvoNative`** The first native parameter and the wall at a finite-arity Veblen value with small index.
- **`RoadWilkenSvoRepaired`** The repaired wall at a finite-arity Veblen value, and the list version of the residual test.
- **`RoadWitnessReduce`** WITNESSES: from tapes to rows. `row_complete`
- **`RoadWitnessReduceValid`** WITNESSES: every full completion of a valid tape is a `Step`.
- **`RoadWitnessRigid`** WITNESSES, forward half: two laws for the witnesses of a row at a fixed height.
- **`RoadmapAudit3`** Exchange 3 Audit Theorems (`lanes/astra/R-roadmap/COMMENT-3.md`). `ImageMover.double_complete` *(theorems by Astra)*
- **`RoadmapCone`** Two tests for a proposed rank interpretation. `fan_spec`
- **`RoadmapDiagonal`** Finite overhead for arbitrary valid tapes. `overhead`
- **`RoadmapHeight`** Which lengths L have, for each n, n points in the relation of order 2: exactly those ≥ C. `rich_iff`
- **`RoadmapOffset`** A flat tape for the seed and the tape of its successor: both valid and stable, with their ranks. `next`
- **`RoadmapPins`** Preserve all old points of a competitor simultaneously, even if some of its later coordinates escape the pure order-two core. `keep`
- **`RoadmapStep`** What the one-step inequality in REPLY actually tests. `test_iff`
- **`RoadmapTriples`** Extra universal laws for canonical ternary reflection. `fixedPair`

### 5.10 Results by Gemini, filed since 24 December, 14:47 (86)

Statements checked by one of our sessions (N:integrate-gemini-1, -2, -3, -4, -5, -7, -8, -9); the proofs by Lean. Earlier files `Gemini*` are not listed here.

- **`GeminiClosureEFirstLimit`** CLOSURE on E: the first limit of walls that the older laws do not pass is no wall; where the next wall is. `next_wall_eq_l_add_D` *(row 26, N:integrate-gemini-1)*
- **`GeminiClosureELimitWalls`** CLOSURE on E: the same step after every (ε₀·ω²)·n, and that it breaks down at ε₀·ω³. `not_wall_lOm_le_add_D` *(row 5, N:integrate-gemini-2)*
- **`GeminiClosureEOmegaAddKTower`** CLOSURE on E: the first wall after every ε₀·ω^(ω+k) and after ε₀·ω^(ω·2), with the periods. `wall_WOmK` *(rows 5, 26, N:integrate-gemini-7)*
- **`GeminiClosureEOmegaPowOmega`** CLOSURE on E: the first wall after ε₀·ω^ω and the period of the walls after it. `wall_WOm` *(rows 5, 26, N:integrate-gemini-7)*
- **`GeminiClosureEWallTower`** CLOSURE on E: the next wall after every ε₀·ω^(k+2), and that nothing from ε₀·ω^ω to below ε₀·ω^ω+ε₀·ω+ω is guarded. `not_wall_LT_lt_WT` *(row 5, N:integrate-gemini-4)*
- **`GeminiClosureIBrokenSuitable`** CLOSURE on I: a row that breaks the closure is suitable; exact form of a failure at a limit of cuts. `broken_suitable` *(row 4, N:integrate-gemini-7)*
- **`GeminiClosureILastCutHeads`** CLOSURE on I: the last cut with S a positive core, which facts a copy has to keep. `posCore_lastCut_eq_iff_kept` *(row 4, N:integrate-gemini-3)*
- **`GeminiCrossRootCmpCTabU`** `cmpC` with the table `tabU` answers exactly if both tapes have a name. `cmpC_of_mid` *(row 17, N:integrate-gemini-9)*
- **`GeminiCrossRootCovECovADisagree`** `covA` yes and `covE` no for a pair in `OrdA` with 7 and 9 rows. `not_covE_eq_covA_on_ordA` *(row 18, N:integrate-gemini-9)*
- **`GeminiCrossRootD3ExactRank`** The rank of the pointer over D₃ is ν, the rank of `gainLimit`. `omegaPointer_D₃_exact_rank` *(row 7, N:integrate-gemini-9)*
- **`GeminiCrossRootEpsLevel`** Names up to φ(ω,0), a computable table of blocks. `names_tabPhiOm` *(row 25, N:integrate-gemini-1)*
- **`GeminiCrossRootEpsPhiOmegaPlusOne`** Names up to φ(ω+1,0), a computable table of blocks. `names_tabOmPlusOne` *(rows 13, 25, N:integrate-gemini-7)*
- **`GeminiCrossRootEpsTransfinite`** Names up to φ(ω,φ(ω,0)), a computable table of blocks. `names_tabTrans` *(rows 13, 25, N:integrate-gemini-4)*
- **`GeminiCrossRootOmegaNonIsolated`** The rank of ω-pointers over certain bodies that are not isolated. *(row 7, N:integrate-gemini-2)*
- **`GeminiCrossRootOmegaNonIsolatedGeneral`** The a·ω law for ω-pointers fails for a body with two rows. `not_forall_nonisolated_omegaPointer_mul_omega` *(row 7, N:integrate-gemini-7)*
- **`GeminiCrossRootOneCopyTriple`** The ranks with 0, 1, 2 copies do not fix the rank of a limit tape; infinitely many such pairs. `refute_one_copy_triple_family` *(row 32, N:integrate-gemini-9)*
- **`GeminiCrossRootRestDecided`** `RestK` and `OrdR` are decided by a program. *(row 14, N:integrate-gemini-1)*
- **`GeminiCrossRootRowOrderMonotone`** A well-quasi-order on `OrdA` along which the rank is monotone. *(row 18, N:integrate-gemini-2)*
- **`GeminiCrossRootThirdCallExact`** The exact bound L+16 ≤ 3p for one call, for every L ≥ 14 but L = 15. `third_one_call_ge_14_ne_15` *(row 15, N:integrate-gemini-7)*
- **`GeminiCrossRootThirdCallFifteen`** The bound (L+16)/3 for one call for all L ≥ 14. `third_one_call_ge_14` *(row 15, N:integrate-gemini-9)*
- **`GeminiCrossRootThirdCallSevenLean`** No tape of the recursive class has a row of more than 6 entries; the bound L+16 ≤ 3p for one call, from L = 22 on. `treeIn_le_six` *(row 15, N:integrate-gemini-4)*
- **`GeminiCrossRootThirdTwoCalls`** Two calls lead from p rows to at most 4p−9; the factor 4 is needed. `treeIn_two_calls_four` *(row 15, N:integrate-gemini-7)*
- **`GeminiMeasLongOrders`** One measure: one moving map with sums along longer orders. `one_mover_long_orders_equiv` *(row 21, N:integrate-gemini-2)*
- **`GeminiMeasSmallClassAudit`** One measure: single steps of the program for one moving map; the theorem itself stays by hand. *(row 29, N:integrate-gemini-2)*
- **`GeminiMeasSmallClassLean`** One measure: copies of a pattern with sums and at most one moving map shrink to bounded seeds; the program itself stays by hand. `oneMover_shrink_bounded_seeds` *(row 29, N:integrate-gemini-5)*
- **`GeminiMeasTermCalculus`** One measure: patterns in which every point is named by a term: occurrence, least copies, comparison, recovery. `ki_termPresented_has_least_copy` *(row 22, N:integrate-gemini-9)*
- **`GeminiMeasThreeMovers`** One measure: three moving maps with sums, the reduction. `compile3_iff_nat` *(row 21, N:integrate-gemini-2)*
- **`GeminiMixedDescentThreshold`** Mixed: least place to which a word 4 ↦ 256 can send 8 and 16. `triple_seed_act_16_ge_65536` *(rows 11, 30, N:integrate-gemini-9)*
- **`GeminiMixedPairWordFourMinima`** Mixed: which words 4 ↦ 256 cannot lead to a smaller chart. `pairWord_four_minima` *(rows 11, 30, N:integrate-gemini-9)*
- **`GeminiMixedReturns256Lt16`** Mixed: which r < 16 have `Returns 256 r`. `returns_256_iff_lt_sixteen` *(rows 11, 30, N:integrate-gemini-9)*
- **`GeminiMixedReturns65536`** Mixed: `Returns y 4` with y > 256 needs y > 65536 (`GeminiMixedReturnsFourFar` says more). `not_returns_65536_four` *(rows 11, 30, N:integrate-gemini-9)*
- **`GeminiMixedReturnsBarrier`** Mixed: `Returns y 1` exactly for y = 2^(2^k). `returns_one_iff` *(rows 11, 30, N:integrate-gemini-9)*
- **`GeminiMixedReturnsFiveToFifteen`** Mixed: which y have `Returns y r`, r = 5 to 15, below 2^(2^2059). `not_returns_five_to_fifteen_gt_256_lt_tower` *(rows 11, 30, N:integrate-gemini-9)*
- **`GeminiMixedReturnsFourFar`** Mixed: no y with 256 < y < 2^(2^2059) and `Returns y 4`. `not_returns_four_lt_tower` *(rows 11, 30, N:integrate-gemini-9)*
- **`GeminiMixedReturnsFourLtTower`** Mixed: `Returns y 4` below 2^(2^2059) for y = 5, 6, 8, 16, 256 only. `returns_four_iff_lt_tower` *(rows 11, 30, N:integrate-gemini-9)*
- **`GeminiMixedReturnsFullBandFar`** Mixed: for 2 ≤ r < 256 no y with 256 < y < 2^(2^2059) and `Returns y r`. `not_returns_below_256_lt_tower` *(rows 11, 30, N:integrate-gemini-9)*
- **`GeminiMixedReturnsThreeLtTower`** Mixed: `Returns y 3` below 2^(2^2059) for y = 4, 256 only. `returns_three_iff_lt_tower` *(rows 11, 30, N:integrate-gemini-9)*
- **`GeminiMixedReturnsTwoBarrier`** Mixed: `Returns y 2` for y ≤ 65536. `returns_two_le_65536_iff` *(rows 11, 30, N:integrate-gemini-9)*
- **`GeminiMixedSeedPlaces`** Mixed: places 7 to 10 of a least chart of the seed, bounds and necessary conditions. *(row 11, N:integrate-gemini-7)*
- **`GeminiMixedSeedUpperJ13J14`** Mixed: named upper bounds for the sixth number v of the seed, under total F. `least_seed_upper_bounds` *(row 11, N:integrate-gemini-9)*
- **`GeminiMixedTripleCompose`** Mixed: if c ↦ i ↦ e and i ↦ e ↦ t, then c ↦ e ↦ t. *(row 30, N:integrate-gemini-9)*
- **`GeminiMixedTripleNonMono`** Mixed: a larger middle number can allow a smaller last one. `triple_not_monotone_in_second` *(row 30, N:integrate-gemini-9)*
- **`GeminiPatOrdFourPairs`** Patterns: none of the four open pairs of order 3 is decided by the rules. `all_four_pairs_undecided_by_DWRT` *(row 35, N:integrate-gemini-9)*
- **`GeminiPatOrdHigherLSR`** Patterns: the rule for higher rows, with a chain condition; a pair for N = 4. `canonicalValue_Q_eq_B` *(row 35, N:integrate-gemini-9)*
- **`GeminiPatOrdLimitClosureThreshold`** Patterns: limits β of ≤ₘ-successors δ of a with δ ≤ᵣ β are ≤ₘ-successors of a exactly for m ≤ r+2. `limit_closure_threshold_iff` *(row 35, N:integrate-gemini-9)*
- **`GeminiPatOrdLimitThreeAdditive`** Patterns: limits of ≤₃-successors for pure and additive patterns; the limit question answered with no. *(row 35, N:check-limit-three)*
- **`GeminiPatOrdPairPA`** Patterns: the four pairs have equal values, for all rows m ≥ 3 in place of 3. `canonicalValue_three_all_four_pairs` *(row 35, N:integrate-gemini-9)*
- **`GeminiPatOrdRefuteAllCN`** Patterns: C_N is false for every N ≥ 3: a pair with equal values that the rules D, W, R, T⁺ leave undecided. `canonicalValue_QN_eq_BN` *(rows 33, 35, N:integrate-gemini-9)*
- **`GeminiRankWideSideFiveRows`** RANK (W): 11 of 23 tapes with five rows and width 6 give no rank above width 5; the other 12 are reduced to 9 limit tapes. *(row 3, N:integrate-gemini-7)*
- **`GeminiRecoverAppCoinc`** RECOVER: two points: when a·b and a agree at a point, and the words wᵐ and wᵐ·wᵏ. `two_invariant_compPow_app_compPow` *(row 12, N:integrate-gemini-8)*
- **`GeminiRecoverAppCompTowerCoinc`** RECOVER: two points: where a·b and a∘b agree, and pairs of words of this kind. `two_invariant_pair_app_comp` *(row 12, N:integrate-gemini-8)*
- **`GeminiRecoverAppPrefixCancel`** RECOVER: any finite number of points: a common word in front does not change the question. `recover_image_app_iff` *(row 12, N:integrate-gemini-8)*
- **`GeminiRecoverAtlasSix`** RECOVER: equal tables for n = 6. `atlas_six_eq`, `recover_iff_from_seven` *(row 12, N:integrate-gemini-8)*
- **`GeminiRecoverBandSeparatedPowers`** RECOVER: any finite number of points: powers of words in separate bands. `fin_invariant_band_separated_powers` *(row 12, N:integrate-gemini-8)*
- **`GeminiRecoverBandThreeSeven`** RECOVER: n = 7, points in [μ₄, γ(4)). `upperBand3Atlas_seven_eq` *(row 12, N:integrate-gemini-8)*
- **`GeminiRecoverBarrierBand`** RECOVER: n = 8, points from γ(4) on. `bandAtlas_eight_four_eq` *(row 12, N:integrate-gemini-8)*
- **`GeminiRecoverCompCoinc`** RECOVER: two points and two words: the exact remaining question. `two_invariant_pair_iff_coinc` *(row 12, N:integrate-gemini-8)*
- **`GeminiRecoverFifthBandNine`** RECOVER: n = 9, points from γ(4) on; the reduction to smaller tables. `fifthBandAtlas_nine_eq`, `scaledBandAtlas_eq_of_atlas_eq` *(row 12, N:integrate-gemini-8)*
- **`GeminiRecoverLowerBand`** RECOVER: every n, points below μ. `lowerBandAtlas_eq` *(row 12, N:integrate-gemini-8)*
- **`GeminiRecoverMuBandEight`** RECOVER: n = 8, points in [μ, γ(2)). `r4BandAtlas_eight_eq` *(row 12, N:integrate-gemini-8)*
- **`GeminiRecoverMuBandSeven`** RECOVER: n = 7, points in [μ, γ(2)). `r4BandAtlas_seven_eq` *(row 12, N:integrate-gemini-8)*
- **`GeminiRecoverMultiPoints`** RECOVER: any finite number of points, patterns without a word between points and patterns with one word. `fin_invariant_singleton` *(row 12, N:integrate-gemini-7)*
- **`GeminiRecoverR5BandEight`** RECOVER: n = 8, points in [γ(2), σ). `r5BandAtlas_eight_eq` *(row 12, N:integrate-gemini-8)*
- **`GeminiRecoverR5BandSeven`** RECOVER: n = 7, points in [γ(2), σ). `r5BandAtlas_seven_eq` *(row 12, N:integrate-gemini-8)*
- **`GeminiRecoverR6BandSeven`** RECOVER: n = 7, points in [σ, γ(3)). `r6BandAtlas_seven_eq` *(row 12, N:integrate-gemini-8)*
- **`GeminiRecoverScalingEmbedLift`** RECOVER: Laver tables: from A_m to A_(m+1) for multiplication by 2^r. `scalingEmbed_succ_iff_eighth` *(row 12, N:integrate-gemini-8)*
- **`GeminiRecoverScalingEmbedTwo`** RECOVER: Laver tables: multiplication by 4 maps A_m into A_(m+2) exactly for m ≤ 4, by odd powers of 2 only for m ≤ 2. `scalingEmbed_two_iff_le_four` *(row 12, N:integrate-gemini-8)*
- **`GeminiRecoverSelfAppSemigroup`** RECOVER: any finite number of points: words composed from w and w·w. `multi_invariant_selfAppSemigroup` *(row 12, N:integrate-gemini-8)*
- **`GeminiRecoverThirdBand`** RECOVER: n = 7, points from γ(4) on. `thirdBandAtlas_seven_eq` *(row 12, N:integrate-gemini-8)*
- **`GeminiRecoverThirdBandEven`** RECOVER: even n: which rows are live at 2^(n−3). `live_at_sub_three_even_subset` *(row 12, N:integrate-gemini-8)*
- **`GeminiRecoverTowerMonoid`** RECOVER: two points: words composed from w, w·w, w·(w·w), …. `two_invariant_towerMonoid` *(row 12, N:integrate-gemini-8)*
- **`GeminiRecoverTwoCodeSingleEdge`** RECOVER: two points, two words: patterns in which no pair of points is joined by both words. `two_invariant_two_codes_single_edge` *(row 12, N:integrate-gemini-8)*
- **`GeminiRecoverTwoPoints`** RECOVER: two points and unrelated movers, equivalent to equal tables for every n. `two_recover_iff_from_six` *(row 24, N:integrate-gemini-3)*
- **`GeminiRecoverUpperBandParity`** RECOVER: every n ≥ 4, points from γ(n−2) on. `upperBandAtlas_eq_unconditional` *(row 12, N:integrate-gemini-8)*
- **`GeminiSeedTransport`** Mixed: one word cannot carry a small failure of the seed over to 4 and 256. `transport_destroys_failure` *(row 30, N:integrate-gemini-7)*
- **`GeminiTrackAExactTransfer`** Track A: transfer between pairs, more settled pairs. `exactAt_root_0_11_iff_0_7` *(row 28, N:integrate-gemini-1)*
- **`GeminiTrackAInvAndI2`** Track A: what transfer gives for i = 2. `no_rangeU_2_transfer_other_above_12` *(row 20, N:integrate-gemini-2)*
- **`GeminiTrackAInvBandExclusion`** Track A: a word in `Inv i` moves no number to a new place from κᵢ on and below κᵢ₊₁. `no_inv_transfer_in_band_root` *(rows 20, 28, N:integrate-gemini-9)*
- **`GeminiTrackAInvObstructions`** Track A: W 66 and W 108 are not in `Inv 0`. `W66_not_mem_inv_0` *(rows 20, 28, N:integrate-gemini-7)*
- **`GeminiTrackAInvSeparation`** Track A: equal tables up to κ₄ do not decide `Inv`. `dyadic_4_separates_above_kappa4` *(rows 20, 28, N:integrate-gemini-7)*
- **`GeminiWeakBaseAnyStepCover`** WEAK BASE: covering statements without the condition on the first row. *(row 23, N:integrate-gemini-1)*
- **`GeminiWitnessForwardD4ThirtyTwo`** WITNESSES (F): d = 4, n ≤ 32, under total F. `four_every_through_thirtytwo` *(rows 2, 8, 27, N:integrate-gemini-9)*
- **`GeminiWitnessForwardD4Tower2059`** WITNESSES (F): d = 4, all n with q + n < 2^2059. `four_every_lt_tower2059` *(rows 2, 8, 27, N:integrate-gemini-9)*
- **`GeminiWitnessForwardFirstCase`** WITNESSES (F): the raised family at n = 4d, first cases. `not_triple_16_256_65536` *(row 8, N:integrate-gemini-3)*
- **`GeminiWitnessForwardFiveD`** WITNESSES (F): the raised family for d = 4 and n < 32. `every_d4_lt_32` *(rows 2, 8, 27, N:integrate-gemini-7)*
- **`GeminiWitnessForwardSplitBoundComplete`** WITNESSES (F): the three results that `GeminiWitnessForwardSplitBound` left unproved. *(row 8, N:integrate-gemini-3)*

### 5.11 Results by Dot, filed on 24 December, evening (119 modules, 14 end modules)

Statements checked by one of our sessions (N:integrate-dot-1, where all modules stand by group); the proofs by Lean. Here only the modules that no other of them imports. Earlier files `Dot*` are not listed.

- **`DotIClosurePositiveRepairFiniteTargetLower`** CLOSURE on I, S no positive core: the chain that narrows the first failure. `lower_to_finite_target`
- **`DotRankWidthFiveReplayOver`** RANK: the call of one row over a pair, with any rows between. `over_grow`
- **`DotRankWidthFiveReplayPlainFrame`** RANK: movable blocks as frames. `dotPlainPairAllows`
- **`DotRankWidthFiveReplaySeamCopy`** RANK: copies of a word beside the seam stay aligned. `copied_aligned`
- **`DotRankWidthFiveReplaySeamRanked`** RANK: words with aliases over a fixed prefix have a rank. `ladder_decorated_ranked`
- **`DotRankMovingHeaderDouble`** RANK: movable blocks are closed under the second relay. `dot_block_double`
- **`DotRankMovingHeaderNativePair`** RANK: a native pair is allowed. `dot_native_unit_allows`
- **`DotRankMovingHeaderRouteReturn`** RANK: the route returns, and its length. `route_return_len`
- **`DotRankMovingHeaderAliasClass`** RANK: aliases of rows with a recorded donor, to every depth. `dotAnyMacroClass`
- **`DotRankMovingHeaderLooseAliasClass`** RANK: the same with less asked of the donor. `dotLooseAnyMacroClass`
- **`DotRankMovingHeaderPairAlias`** RANK: aliases of a pair lead back to the pair; no rank statement. `dotAnyPairClass`
- **`DotRankMovingHeaderD2Reduction`** RANK: D₂ has a rank iff every tape of one family has one. `D2_rank_iff_stripes`
- **`DotWitnessRaisedBandFork`** WITNESSES (F): the raised family for d = 4, n = 16. `every_four_sixteen`
- **`DotWitnessRaisedBandSourceClass`** WITNESSES (F): where a second source can lie. `no_source_between`

### 5.12 Groups filed on 25 December (40)

One line per group; some of the modules `Road*` among them stand singly above as well. Modules `Gemini*` are by Gemini, statements checked by one of our sessions. A theorem is named with its module.

- **`MatrixTape*, ParentMatrix`** (10 modules, ours) Bashicu matrices given by their parents, and one explicit family of tapes `rankWitness K`: all standard matrices have only finite paths of expansions iff each of these tapes has a rank; if every valid tape has a rank, no good matrix has an infinite path; the ranks have the same supremum as the seeds and lie below the cores of the additive patterns. `MatrixTapeEnd.standard_end_iff_ranked`, `MatrixTapeOrder.rankWitness_size`, `MatrixTapeCore.rankWitness_lt_core` *(N:zfc-lower-lean)*
- **`MatrixValue, QiControl, QiUnprovable, BoundedForm, QiForm`** (ours) Qi's f on matrices is monotone in the argument, under prefixes and under covers; it bounds the length of paths of expansions with growing indices; no good matrix has an infinite path of calls; so no Bashicu matrix controls the search for bounds of f. "f is total" as a sentence ∀e ∀m ∃w Q with Q bounded. `MatrixTape.Value.le_cover`, `MatrixTape.walk_le`, `BoundedForm.sg_of_partrec`, `QiForm.exists_form`, `QiForm.no_certificate_pair` *(N:zfc-total-f)*
- **`RoadMatrix*`** (3 modules, ours) Calls on matrices and expansions, compared by covers (idea: hzyhhzy); the parent form is BM4; each `rankWitness K` has a rank, without hypothesis. `RoadMatrixCovers.expansionsEnd_of_callsEnd`, `RoadMatrixBridge.form_expand`, `RoadMatrixTapeTypes.rankWitness_type` *(N:zfc-matrix-bridge)*
- **`RoadDisplay*`** (3 modules, ours) One display with n+1 points ranks all valid tapes of width at most n; what the proof really needs; long charts give displays. No display is shown to exist. `RoadDisplayWidth.ranked_of_display`, `RoadDisplayWeak.ranked_of_weak`, `RoadDisplayLongChart.available_of_longCharts` *(N:zfc-displays-lean, N:zfc-weak-displays)*
- **`RoadIblp*`** (20 modules, ours) Tapes covered by diagrams of the iBLP system have ranks, among them D and 37 tapes with five rows: **under the hypothesis `Facts D`**, facts from an outside file that is not in this repository. `RoadIblpRuleE.covered_ranked`, `RoadIblpRuleE.rawD_ranked`, `RoadIblpFive.five_ranked` *(N:zfc-iblp-lean, N:zfc-facts)*
- **`RoadWalls3*`** (4 modules, ours, on modules by Dot) Hard walls of order n ≥ 2: the first new wall of order 3 is a value; a least hard wall that is no value has an index in the range of φ_(ω·2). The converse for n = 3 is proved in the other modules `RoadWalls3*` (16): in pure R₃ every hard wall below the core bound is a value, minimal coverings are unique and add no relation, every pattern of order 3 occurs. `RoadWalls3CoverExact.walls3`, `RoadWalls3Unique.min_unique`, `RoadWalls3Patterns.pattern_occurs`, `RoadWalls3FirstRoofValue.first_roof_value`, `RoadWalls3SecondLimit.converse_iff_phi`, `RoadWalls3SecondLimit.converse_three_iff_phi` *(N:first-roof, N:integrate-dot-walls3)*
- **`DotWalls3EpsilonRoof*`** (143 modules, by Dot, statements checked by one of ours) The exact values of hard walls whose index is an epsilon number, a fixed point of φ_r, a value of φ_ω or a fixed point of φ_(ω+r), if all earlier walls are values; for the next level a lower bound (`DotWalls3EpsilonRoofSecondDepth.second_depth_lower`). *(N:integrate-dot-walls3, N:integrate-dot-longport)*
- **`DotWalls3Transfinite*`** (30 modules, by Dot, statements checked by one of ours) Pure R₃ below L·ω, L = T·E: walls, values and a comparison by a finite reduction. *(N:integrate-dot-2-walls)*
- **`DotWitness{ForkRecord, GeneralRecord}*`** (24 modules, by Dot, statements checked by one of ours) WITNESSES (F): under total F: the raised family for d = 8, n ≤ 64; the finite form of (F) for every tape. *(N:integrate-dot-2)*
- **`Dot{RankD2Outer, RankRelativeMacro}*`** (38 modules, by Dot, statements checked by one of ours) RANK: certificates for further rows of D₂; whether D₂ has a rank stays open. `DotRankD2OuterFourthRoute.D2_fourth_route`, `DotRankRelativeMacroD2Rich.D2_stripes_rich` *(N:integrate-dot-2)*
- **`DotIClosureCorePredecessor*`** (11 modules, by Dot, statements checked by one of ours) CLOSURE on I, S no positive core, b a positive core with a pin from the last cut: three possibilities are left. `DotIClosureCorePredecessorWideBarrier.core_predecessor_wide_barrier`, `DotIClosureCorePredecessorDisplacedRoot.nonpin_core_long_gap` *(N:integrate-gemini-9)*
- **`RoadOrderThreePlain*`** (4 modules, ours) Order 3 stated from mathlib alone: the hard walls of pure R₃ below the core bound are the values, with addition not; gaps of the core; the enumeration and the law of the walls. `RoadOrderThreePlainProof.orderThree` *(N:order-three-plain)*
- **`RoadStrengthPlain*`** (3 modules, ours) The standard matrices with at most n+1 rows have order type at most that of the core of Rₙ⁺, n ≥ 1, from definitions on top of mathlib. `RoadStrengthPlainProof.strength` *(N:strength-plain)*
- **`RoadRomega*`** (3 modules, ours) All standard matrices, with any number of rows, have smaller order type than the core of R_ω, with and without addition. `RoadRomegaPlainProof.romega` *(N:romega-z2)*
- **`RoadRulesGap`** (ours) For n ≥ 3 no sound rules generate initial segments of the ordinals. Nothing on whether rules decide the order of values. `RoadRulesGap.rules_gap`, `RoadRulesGap.no_generation` *(N:rules-gap)*
- **`RoadChainsTwo`** (ours) Chains cover every pattern with addition; for order 2 the core lies below Λ iff there are chains of each finite length below Λ. `RoadChainsTwo.chain_cov`, `RoadChainsTwo.core_two_lt_iff` *(N:chains-two)*
- **`RoadWallsAdd*`** (11 modules, ours) Patterns with addition: for orders 2 and 3 minimal coverings add no relation and are unique, isominimal copies exist, and the laws are necessary and sufficient for a pattern to occur; for n ≥ 3 some hard wall below the core bound is no value; for n ≥ 1 the list of the hard walls. `RoadWallsAddThree.minimal_exact_add`, `RoadWallsAddUniqueCore.isoCopy_add`, `RoadWallsAddPatOccurs.occurs_iff`, `RoadWallsAddGap.wall_not_value`, `RoadWallsAddLaw.walls_enumerated`, `RoadWallsAddLaw.law_one` *(N:isominimal-three-add, N:patterns-add-occur, N:walls-add-law)*
- **`RoadCompensOne*`** (10 modules, ours) The compensation conjecture for n = 1: the core of R₁⁺ and the core of pure R₂ have the same order type, 1^∞. `RoadCompensOne.compensation_one`, `RoadCompensOne.mu_eq`, `RoadCompensOnePlainProof.compensOne` *(N:compensation-one, N:compensation-one-plain)*
- **`RoadFreeExt*`** (13 modules, ours) The free extension of a chain of k points of order 2 by Carlson's generating rules is well-founded. `RoadFreeExtMain.chains` *(N:chains-two-lean)*
- **`RoadCoreGen*`** (11 modules, ours) The core of R₂⁺ is the union of initial segments isomorphic to Carlson's generated orders C_k^∞, and a program lists their points. `RoadCoreGenCore.core_generated`, `RoadCoreGenComp.core_type_prog` *(N:core-two-generated)*
- **`RoadCoreTwoPlain*`** (7 modules, ours) The same from definitions on top of mathlib; the program is primitive recursive; a short proof that its points are well-ordered. `RoadCoreTwoPlainProof.coreTwo`, `RoadCoreTwoPlainRec.prog_prim`, `RoadCoreTwoPlainCount.points_wf` *(N:core-two-plain, N:count-program)*
- **`RoadCarlson{Def, Elem}`** (ours) Carlson's Definition 5.3 (2009), with one word changed: a ≤ₖ b by elementarity implies his relation, k = 1, 2. The converse for k = 2 is not proved here. `RoadCarlsonElem.inf₂_of_row`, `RoadCarlsonElem.hyp_of_presents` *(N:carlson-variant)*
- **`RoadTwo{Term, Std, End}`** (ours) The standard two-row matrices have type κ₂ = 1^∞. `RoadTwoEnd.type_two`, `RoadTwoEnd.first_case_true` *(N:strength-two)*
- **`RoadPatMatAdd{Chain, Gen, Mono, One, Sup, Two}, RoadCompens`** (7 modules, ours) The compensation conjecture: its two halves as statements; the lower half for n = 1; for n ≥ 1 a sufficient condition for one half, and that the simpler condition is false. `RoadPatMatAddOne.lower_one`, `RoadPatMatAddTwo.below_H`, `RoadPatMatAddMono.av_not_monotone`, `RoadPatMatAddSup.half_of_chains` *(N:compensation-pure)*
- **`RoadStrength, RoadStrengthGap`** (ours) When the pure patterns of order N and the standard matrices with N rows have the same type: a criterion; one gap between matrix values measured for N = 3. `RoadStrength.answer_eq_iff`, `RoadStrengthGap.gap_exact` *(N:strength-three)*
- **`RoadRowCrossing, RoadWallsDef, GeminiWallsCrossingGeTwo`** (two ours, one by Gemini) The first relation that a minimal covering adds in pure Rₙ needs a crossing, with s ≥ 2; statements with k blocks of quantifiers below a point. `RoadRowCrossing.crossing_row`, `GeminiWallsCrossingGeTwo.crossing_row_ge_two`, `RoadWallsDef.Sg.transfer` *(N:walls3-cover-row, N:integrate-gemini-10)*. `GeminiWallsFourArch`: such a crossing with s = 2 needs an arch over it. `crossing_row_four_arch` *(row 37, N:integrate-evening)*
- **`RoadPatOrdNotCN, GeminiPatOrdLSRIncomplete`** (one ours, one by Gemini) Patterns: derivations by D, W, R, T, T⁺ in any order do not decide all pairs, for every N ≥ 3. With the new rule, N = 3: it is sound, and there is a candidate pair; that this pair refutes completeness is proved in `GeminiPatOrdLSRRefute` (`not_CN_LSR`, N:integrate-evening). `RoadPatOrdNotCN.not_CN`, `GeminiPatOrdLSRIncomplete.derivesLSR_sound`, `GeminiPatOrdLSRIncomplete.hasPatCoverTop_PStar_iff_BStar` *(row 35, N:walls3-cover-row, N:integrate-gemini-12)*
- **`RoadEmptyHypotheses`** (ours) Two of our records of hypotheses are contradictory, so the theorems with them say nothing as they stand. `RoadEmptyHypotheses.sec5_empty`, `RoadEmptyHypotheses.thm44_empty` *(N:empty-hypotheses)*
- **`GeminiRecover{TowerMonoidMulti, PassiveLowerLift, ActiveLowerLift}`** RECOVER, any finite number of points: words composed from w, w·w, w·(w·w), …, and unions of sets of words with separate critical points under conditions. `GeminiRecoverTowerMonoidMulti.multi_invariant_towerMonoid`, `GeminiRecoverActiveLowerLift.multi_invariant_towerMonoid_chain` *(row 12, N:integrate-gemini-11, N:integrate-gemini-12)*
- **`GeminiRecover{KappaShiftCoinc, UnequalShiftDominance, SubThresholdDominance, AppCompAdjunction, PureAppPair, RightCompCoinc, RightCompCoincPairs, RightCompSep, LeftCompDichotomy, CommutatorSep, StabCommutator, RightAppSep, LeftPowCompBounds, AppCompDominance, AppCompFullDichotomy, ZeroBitCoinc, PrefixListAdjunction}`** (17 modules) RECOVER, two points and two words, by the shift of the words; the first three have the general statements, the others families of pairs. `GeminiRecoverKappaShiftCoinc.two_invariant_of_codeShift_eq`, `GeminiRecoverPureAppPair.two_invariant_pair_pureApp` *(rows 12, 24, N:integrate-gemini-10, -11, -12)*
- **`GeminiTrackAInvPullback, GeminiSeedJ11J13Order`** Track A: more words that are not in `Inv i`; Mixed: the order of named upper bounds for the seed. `GeminiTrackAInvPullback.not_mem_inv_0_of_eval6_pullback`, `GeminiSeedJ11J13Order.named_order_chain` *(rows 20 and 11; N:integrate-gemini-9, N:integrate-gemini-12)*
- **`DotLongPort*`** (10 modules, by Dot, statements checked by one of ours) Calls from a right-clean starting tape: among the long rows longer than those of the start, the first point of V determines the last point of U. Without the condition this is false. Nothing on ranks. `DotLongPortInvariant.rightClean_reaches`, `DotLongPortPayoff.grown_ports_unique` *(row 39, N:integrate-dot-longport)*
- **`CodexForward*`** (36 modules, by Codex, statements of the end theorems checked by one of ours) WITNESSES (F): under total F the solver does not always keep a minimal chart minimal; on the raised family the greatest matching number does; where the solver is right. `Raised.not_universal`, `Raised.streak`, `Raised.Range.greatest_least`, `Raised.four_every`, `Raised.eight_every` *(rows 2, 8, 27, N:integrate-evening)*
- **`CodexCrossRoot*`** (42 modules, by Codex, statements of the end theorems checked by one of ours) CROSS-ROOT: programs for names on all classes up to `OrdG` and on a larger one; what is left of the main question. End module `CodexCrossRootCoverage`. `namesC`, `namesG`, `WeakWords.names_words`, `WeakWords.main_iff_remaining` *(rows 1, 13, 25, N:integrate-evening)*
- **`CodexRecover*`** (22 modules, by Codex, checked in the same way) RECOVER: any two words on two points; families of words; reductions for more words. `Two.two_words`, `Both.signed_chains`, `Rules.two_iff_tests_from` *(rows 12, 24, N:integrate-evening)*
- **`CodexMinima{Crossing, Nested, Transfer}`** (3 modules, by Codex, checked in the same way) MIXED-MINIMA: the question for all Mixed tapes as five tests on the seed and one statement on later rows. `CodexMinimaTransfer.mixed_least_iff`, `some_mixed_iff` *(rows 11, 30, N:integrate-evening)*
- **`CodexFirstRoof*`** (13 modules, by Codex, checked in the same way) Copies of points above a first failing roof: two points anywhere, three at the boundary. Nothing on ranks. `copy_two`, `copy_boundary`, `three_obstruction` *(row 36, N:integrate-evening)*
- **`DotWidthFourDisplay*`** (5 modules, by Dot, statements checked by one of ours) Certificates for all tapes of width n exist exactly if long charts do, n ≥ 4. Neither is shown to exist. `cert_iff_long_plain`, `universal_iff_cert` *(N:integrate-evening)*
- **`DotRankD2Virtual*, DotEClosurePrincipalDesert*`** (17 and 2 modules, by Dot, checked in the same way) Two attempts that were given up: blocks for D₂, without a rank; the least ordinal above all walls on E is a power of ω. `DotEClosurePrincipalDesert.global_desert_power` *(rows 31, 5, N:integrate-evening)*
- **`GeminiRecover{BandThreeMulG0Seven, BandThreeUpperEight, R6BandEightComplete, MuBandNine, FirstFailureReflection}`** (5 modules, by Gemini, checked in the same way) RECOVER: further parts of the tables for n = 7, 8, 9; a least point of failure is an epsilon number. *(rows 12, 24, N:integrate-evening)*

### 5.13 Provisional and left out

By Gemini, delivered on 16 December, filed on 24 December after small repairs of proofs; only the lists of theorems were compared, no second reader, and no target uses them (N:integrate-old). The heads of the files say what is missing.

- **`TransfiniteVeblenFundSys`** Fundamental sequences for codes below the large Veblen ordinal; no Bachmann property. `fsL1_strictMono`
- **`Wilken2026FundSeq`** `fseq` after Wilken (2026), defined, with values; not shown to be a system of fundamental sequences. `fseq_phi_omega_0`
- **`HardyVisibilitySVO`** Fundamental sequences with the Bachmann property up to the small Veblen ordinal; no Hardy visibility. `bachmannS`

Author unknown, written on 24 December, filed unchanged; statements compared, proofs not read (N:check-e-wall-limit):

- **`JointPinsClosureWallLimit`** CLOSURE on E: the first guarded point from a limit of walls on; S_E = C_E if below S_E it is always a wall (not proved). `stageOne_eq_coreLimit_of_limit_first_guard_wall`
- **`JointPinsClosureTransfiniteEngine`** CLOSURE on E: transfer lemmas for blocks of walls. `reach_of_blocks_transfinite`
- **`JointPinsClosureOmegaMulTower`** CLOSURE on E: the next wall after ε₀·ω^(ω·m+k), for all finite m ≥ 1 and k. `wall_WOmMK`
- **`JointPinsClosureOmegaSqCompression`** CLOSURE on E: the next wall after ε₀·ω^(ω²). `wall_WOmSq`

In `lean/`, but in no root file:

- **`RoadLabelledPatterns`** Patterns of order 2 with labels from any WQO, under coverings: WQO for each bounded rank (the depth of ≤₂ is free), and for one ≤₁-chain with no bound. `rank_wqo`, `code_chain_wqo`, `bad_unbounded` *(N:labelled-wqo)* Unbounded rank is open.
- **`RoadLabelledSpine`** One ≤₁-chain with ≤₁-maximal leaves of a second label: WQO under coverings with no bound, if all leaves lie on one side of the chain; for bounded alternation with labels from any WQO. `left_spine_wqo`, `right_spine_wqo`, `alt_wqo` *(N:labelled-wqo, NOTE-2)*
- **`RoadLabelledLeaves`** One ≤₁-chain without labels, with ≤₁-maximal leaves on both sides that have labels from any WQO: WQO under coverings with no bound on depth or rank. `spine_code_wqo`, `spine_finite_wqo`, `leaf_label_wqo` *(N:labelled-wqo, NOTE-3)* Open with no bound: labels on the chain, and patterns that are not on one ≤₁-chain.

- **`GeminiCrossRootOrdECallOut`** A call leads out of `OrdE`. `call_leads_out` *(row 1, N:integrate-gemini-7)* Lean needs up to 12.3 GB for this file and `tools/build.sh` stops at 6 GB, so it was checked alone (`tools/bigrun.sh`), with the three standard axioms, and has no compiled form in the build folder. Statement checked.
- **`GeminiTrackAInvPullback`** Track A: more words that are not in `Inv i` (see the groups above). It needs 11 to 14 GB; built and replayed on the T14 (N:zfc-d-lower, section 6).
