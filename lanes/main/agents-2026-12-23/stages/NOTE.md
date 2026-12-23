# The stages of ROADMAP.md: the theorem behind each entry of the column "Has"

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-stages`. Read: the Lean library, ROADMAP.md and notes in the repository. No existing module and not ROADMAP.md was changed.

Each entry is restated in a module with all its hypotheses, a docstring in plain words, and a proof that is the cited theorem.

| Module | Rows |
|---|---|
| `RoadCrossRootMainStage0` | stage 0 |
| `RoadCrossRootMainStageThree` | stage 0+ |
| `RoadCrossRootMainStage2b` | stage 2b |
| `RoadCrossRootMainStage2c` | stage 2c |
| `RoadCrossRootMainStageMeasure` | stage 3 |
| `RoadCrossRootMainStageRank` | stage 5 |
| `RoadCrossRootMainStageAlgebra` | Track A |
| `RoadCrossRootMainStageNotes` | A-R1493, 1494, 1564, 1587 |
| `RoadCrossRootMainStage` | imports all eight |

The eight can be imported together. Build: `scratch/build-summary.log` (13641 jobs, EXIT 0). Audit `scratch/AxS.lean`: 178 declarations, only `propext`, `Classical.choice`, `Quot.sound`.

Hypotheses are written: none; F (Laver's F total); I3 (a moving elementary map of a limit rank); M (a normal measure on a well-order); J (`Jumps T F`: a family of base steps that computes a function F; the member used is the epsilon steps, `epsilon_member`, no hypothesis). "Rank" means a rank of the one tape in question. All grades are [Lean] unless another is given.

## (a) Entries that say more than a theorem, first

| Stage | Entry | What the library has | Proposed text |
|---|---|---|---|
| 3 | "small coiteration" | `coiter_terminates_small_measures` gives a stage of agreement in the sense of `StageAgreed`. In that sense any two structures, small or not, agree at the stage ω (`agrees_omega_without_smallness`, restated as `agreement_is_automatic`): the names are constant, the supports are finite, and a seed above both supports decides both sides. So the theorem carries no information about size, and it does not say that the iterates become comparable. | "agreement of small structures with constant names, which holds at every limit stage without a size condition (`agrees_omega_without_smallness`); the first agreement of a pair separated by finite depth is at ω" **Remark (audit 18):** `agrees_omega_without_smallness` is about the stage ω only. For every limit stage the theorem is `DotMeasureGuardedComparison.stageAgreed_of_limit` (θ uncountable). |
| 3 | "Dependent names decide Mitchell order" | For **one candidate name** that is defined on a large set: it represents W below U, or one set shows that it does not (`mitchell_pair_decision`). If it does not, another name may. No program finds a name. What is decided by a set is whether U has any predecessor (`exists_mitchellLT_iff_concentrates_on_measurables`). | "A dependent name is a witness for Mitchell's order, and each candidate name is confirmed or refuted by one set; U has a predecessor iff it concentrates on points with a normal measure" |
| 0 | "The four benchmark results" | All four are there, without hypotheses, but in the pure language: see (b). | "The four benchmark results in the pure language (order, R₁, R₂, without zero and sum)" with the names in (b) |
| Pruned | A-R1494, "in every ω-model of RCA₀" | Families of functions closed under computation. No derivation in the formal system RCA₀. With a normal measure the conclusion of the first clause and both sides of the other two are true outright (`weakbase_right_side`), so the clauses say little as statements; what counts is that the construction is computable from the sequence (`weakbase_push`). `rca0_delta0_ind` is ordinary induction on ℕ: its three hypotheses on the form of the predicate are not used (their names begin with an underscore). | "ordinal-free computable constructions; the formal system is not represented" |
| Pruned | A-R1493, "Peano arithmetic" | The axiom rule takes every list of literals true for all values. This contains every true universal closure of a disjunction of equations and inequations, more than arithmetic proves, and no program decides which lists qualify. That the step lowers the height is a statement about an empty type (`pa_no_refutation`, new, with ordinals); what counts is a step defined without ordinals. "Over PRA" is not formalized. | "a calculus that contains Peano arithmetic, with all true lists of literals as axioms" |
| 5 | title "I3 and I2" | No entry of the column is about I2. | title "I3" or leave, since I2 stands under "Lacks" |

No other entry was found without a theorem.

## (b) The four benchmark results

| Result | Theorem | Exact scope | Weaker than the source in |
|---|---|---|---|
| Which finite patterns occur | `finite_sets_are_patterns`: every finite set of ordinals is a pattern. `patterns_occur`: every pattern on finitely many rationals has a copy. `core_is_segment`, `core_countable`. | No hypothesis. A pattern is given by six finite conditions. The copies lie below C, and the ordinals that occur in an isominimal set are exactly those below C. | The language: order, R₁, R₂. The source has zero and sum as well. |
| Unique pointwise-least copies | `patterns_occur` (second clause), `least_copy_in_core`, `least_copies_agree`, `least_against_coverings`, `least_copy_of_code` | No hypothesis. Least among all coverings, not only among exact copies. Uniqueness follows by antisymmetry on the points of the pattern. | the language |
| Computable comparison of names | `every_point_named`, `names_in_core`, `numbers_computable`, `numbers_compare`, `numbers_program` (names are natural numbers); `pointed_compare` (names are patterns with a marked point); `codes_are_patterns`, `value_in_core`, `test_is_computable`, `test_is_right`, `same_test_everywhere` (codes of patterns, by their greatest ordinal) | No hypothesis. The numbers name exactly the ordinals below C; one machine halts on every pair and answers =, ≤, <, R₁, R₂. A value can have several numbers; equality is one of the answers. `Computable`, not `Primrec`; for the order alone, on other names, `order_primitive` with `order_type` is primitive recursive. For codes of patterns only ≤ is answered, and their values do not exhaust C (`images_differ`). | the language |
| Agreement between hierarchies on shared patterns | `cores_agree`, `cores_equal`, `values_agree`, `two_rows_cover_all`, `more_rows_cover_all` | For a well-order with two relations that satisfy the one-way laws the core is an **initial segment** of the core of R₂. It is all of it if every seed is covered; this is a hypothesis (`cores_equal`), and it is proved for presentations of the first two rows and for the first two rows of any presentation. | the language |

If the fourth result is meant as "agreement between patterns and names", it is `numbers_compare` with `relations_read_off`.

## (c) The table

| Stage | Entry | Restated as | Hypotheses | Remark |
|---|---|---|---|---|
| 0 | the four benchmark results | see (b) | none | |
| 0 | the height C identified independently | `height_is_buchholz`, `height_is_wilken`, `height_is_tape_rank`, `height_is_answer` | none | |
| 0 | primitive recursive well-order of type C, translation to BO addresses (A-R1923) | `order_primitive`, `order_well`, `order_type`, `order_position`, `address_primitive`, `index_primitive`, `index_of_address`, `address_of_index` | none | the translation is between numbers and valid codes |
| 0 | cut-elimination heights, consistency reversal (A-R1912, 1924) | `height_primitive`, `cuts_removed`, `no_empty_sequent`, `consistency_is_wellfoundedness`, `consistency_locally` | none | infinitary rules; derivability, no program on derivations |
| 0+ | comparison when either value is below (b+1)·ω^ω | `first_pair_exists`, `comparison_below`, `bound_is_power`, `order_type_below` | none; (a,b) is the first pair of row three, which exists | `Computable`, the first test also `Primrec` |
| 0+ | signed positions (A-R2233 to 2238) | `signed_core_two`, `signed_core_three`, `signed_core_interval`, `signed_core_repeats`, `unmarked_type_beyond`, `signed_type_beyond`, `signed_restriction` | none; first pair as above | |
| 0+ | WQO criteria on height ideals | `embedding_wqo_iff`, `covering_wqo_iff`, `mixed_covering`, `mixed_embedding_iff` | none | at least two rows; `mixed_covering` is one direction only |
| 2b | recognition from the raw tape | `tape_recognized` | the base steps form a segment | the program takes the base step at position 5 as input |
| 2b | exact comparison | `compare_answers`, `compare_right` | J | |
| 2b | structural WQO | `tapes_wqo`, `tapes_wqo_monotone` | none; J for monotone | |
| 2b | canonical representative of least depth | `canonical_exists`, `canonical_unique`, `canonical_least_depth` | J | least depth among terms of at least that rank |
| 2b | literal base change | `base_change` | J for both bases | |
| 2b | exact order type of positions | `positions_type`, `positions_type_all` | none; J | counts ranks, without repetition |
| 2b | ranked β-calculus (A-R2313) | `beta_ranks`, `beta_cut_free`, `beta_consistent`, `beta_reversal` | J | derivability, no program on derivations |
| 2b | chain name for the exact rank (A-R2404 to 2410) | `chain_name_domain`, `chain_name_exact`, `chain_name_equal`, `chain_name_first`, `chain_name_order`, `chain_name_cofinal` | J | |
| 2b | a translator that runs | `runs_right`, `runs_total`, `runs_domain`, `normal_right`, `normal_total`, `normal_compares`, `run_example`, `run_normal_example` | J; the examples none | no bound for the fuel is stated |
| 2b | least chart of the stem | `stem_chart` | none | one tape |
| 2b | patterns recover only the table data | skipped | | blocked list, RECOVER |
| 2c | validity decidable | `validity` | none | |
| 2c | ranks for every valid tape | `ranks_from_map`, `ranks_from_measure` | I3; M | existence, not a value |
| 2c | same-root comparison, stable roots | `stable_compare`, `stable_names` | valid, stable, rank | |
| 2c | same-root comparison, finitely many unstable tapes | `tame_test`, `tame_primitive`, `tame_compare`, `tame_names`, `tame_iso` | valid, rank, test passed | |
| 2c | the exact condition, the second comparison | `exact_condition`, `second_compare`, `second_silent` | valid, rank | no decision procedure |
| 2c | wrong for some other roots | `wrong_six`, `wrong_five`, `wrong_five_measure`, `wrong_five_map` | none; rank; M; I3 | |
| 2c | list of all pointwise-minimal charts | `minimal_charts` | F | |
| 2c | names on `CompositeInput` | `composite_domain`, `composite_right`, `composite_first`, `composite_compare` | none | epsilon base; the translation answers with some fuel exactly on the class, so the class is enumerable; a decision procedure is not stated. The row says less than is known: names at every supported base are in `composite-bases/NOTE.md` |
| 3 | dependent names and Mitchell's order | `name_or_difference`, `predecessor_iff`, `mitchell_wellfounded` | the measures are given | see (a) |
| 3 | small coiteration | `small_agreement`, `countable_agreement`, `agreement_is_automatic`, `guarded_first_stage`, `guarded_pair`, `depth_separates` | the measures are given; θ regular, uncountable | see (a) |
| 3 | transfinite Mitchell rank below the order type | `rank_at_least`, `rank_exactly`, `rank_finite` | the measure is given | nothing at or above the order type |
| 5 | the algebra with Laver's laws | `all_maps`, `laver_laws` | none; o a limit | the type may be empty without I3 |
| 5 | total F | `total_F`, `free_left_distributive` | I3 | |
| 5 | ranks for all valid patterns | `all_ranks`, `qi_total`, `charts_on_orbit` | I3 | |
| 5 | finite qi walks at critical points | `walks_certified` | I3 | |
| 5 | membership iterations and comparison | `iteration_exists_iff`, `iterable_countable`, `iterable_single`, `iteration_laws`, `lower_parts_compare` | I3 | equivalences; that an iteration along ω₁ exists is not shown. `iteration_laws` needs well-ordered heights, `lower_parts_compare` a well-founded target |
| 5 | support and factorization of movers | `left_division`, `support_infinite`, `support_and_range`, `unique_factorization` | I3 | the last one is a bijection without a program |
| A | initial model with composition | `initial_model`, `initial_injective`, `word_problem` | F | targets: Laver's laws on a well-order |
| A | idempotents and tables | `cuts_are_idempotents`, `seed_representation` | M | the representation exists for every normal measure |
| A | A-R1672 | `names_realized`, `orbit_realized`, `all_names_iff_supply`, `all_orbits_iff_total`, `generator_iff_total`, `finite_solver` | none | equivalences; neither side of the last three "iff" is claimed |
| A | product tails | `tail_spectrum`, `tail_transfer`, `branch_transfer` | F; F and M; F and M | |
| A | predilator fragments | `fragment_wellordered`, `fragment_normal`, `fragment_agrees`, `fragment_type`, `fragments_test` | I3 (F follows) | whether the fragments fit together is open |

## (d) The four notes that the audit had not read

Their row says only "at their stopping points". The statements agree with the notes, with the two remarks in (a).

| Note | Restated as | Hypotheses | Remark |
|---|---|---|---|
| A-R1493 PA-USE | `pa_step_descends`, `pa_consistent`; new `pa_order_wellfounded`, `pa_no_refutation` | none; well-foundedness of the order | see (a) |
| A-R1494 WEAKBASE | `weakbase_chain`, `weakbase_push`, `weakbase_induction`; new `weakbase_right_side` | none; M for the new one | see (a) |
| A-R1564 COMPILER | `compiler_jump`, `compiler_exact`, `compiler_onto`, `compiler_order` | none | below φ(2,0) only, as the note says |
| A-R1587 DOUBLETREE | `doubletree_terms_fail`, `doubletree_no_labels`, `doubletree_runs_rank`, `doubletree_runs_wqo`, `doubletree_runs_wqo_one`, `doubletree_runs_not_wqo`; new `doubletree_same_class` | none; copied pins keep their level for the WQO | the two modules define the class `LoggedFull` differently: the positive theorems ask three conditions more on the first tape. The note calls the failure for k ≥ 2 the sharpness of the condition; this needs the same class, and `doubletree_same_class` proves it there |

## Skipped, by the blocked list
Stage 2a (closure on E and I); `named_invariant` and RECOVER in stage 2b; least copies of Mixed beyond the stem; the lower bounds. The columns "Lacks" and "Next" were not read against theorems, except where section (a) needed it.

## Not checked
The proofs of the cited theorems were not read; Lean checks them. Whether the source has the four benchmark results in just this form was taken from ROADMAP.md and the docstrings, not from the papers.
