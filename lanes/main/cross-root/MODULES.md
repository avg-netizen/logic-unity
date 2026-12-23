# The modules of CROSS-ROOT: what each one proves, and what rests on it

Made by a program (`lanes/main/agents-2026-12-23/library-map/scratch/make.sh`) from the compiled files at commit b936995, 23 December 15:30; the lines in words and the guesses in section 3 are written by hand. 825 modules `LogicUnity.CrossRepo.RoadCrossRoot…`, 233763 lines, 15890 theorems. The prefix `RoadCrossRoot` is left out below.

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
