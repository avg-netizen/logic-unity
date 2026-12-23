# CROSS-ROOT: seventh audit of claims against Lean

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-audit-7`. **CROSS-ROOT itself stays open.**
Audited, as committed: 6fb20a7 (name-parts), 351e63c (fund-seq), 9311aa6 (tape-hardy), 23f5317 (wide-class), 625f42d (wide-reader), 8eb4eb0 and 7e0b4c5 (short-in-ordz), dd202bb (plain-terms), 5eaadc6 (plain-classes), e5058ff (plain-written): their LOG paragraphs, notes, claim files and module headers, and their rows in `cross-root/README.md`.
All statements of the 36 modules were read; proofs were not read, the kernel checks them. Not looked at: tool-4, slow-growing, census, new-saving.

**Result.** 172 claims (table f): 152 match, 9 are unclear, 4 are wrong (3 different points), 7 are overtaken. No proof is in question. One theorem, `joint_gap`, says less than its docstring and the texts. Texts corrected (h); comments in modules are only listed (e).
Grades: m = matches, U = unclear or a hypothesis missing, W = wrong as written, O = overtaken.

## (a) Wrong
- **W1 `joint_gap` does not show that the difference has no bound.** It says: for every n there are P in `OrdZ` and its rank x such that every recursive tape of rank x has at least n rows more. It does not say that a recursive tape of rank x exists. At rank 1 none exists
  (`class_not_one`), so the statement holds there for every n with P the stem (`gap_empty` [Lean]). What was meant is true: **`joint_gap_both`** [Lean] has the recursive tape too, from `eps_joint` and `class_ranks`. Both in `scratch/Gap7.lean`, three usual axioms; since audit-8 in the library, `RoadCrossRootUniqGap`.
  Same remark, not an error: "the class needs 2n+6" in `eps_joint`, `digit_joint`, `seed_joint` is a lower bound only; that the class has the ranks ε_n is `class_ranks` (`class_eps` in `Gap7.lean`).
- **W2** name-parts/NOTE.md cites `ord_leadP`, which does not exist; the theorem is `ord_headP`.
- **W3** LOG (tape-hardy): "for every ranked tape … if only rule 3 raises k, it ends exactly at the Hardy function of the rank". `run_hardy` needs a `Root R` and P in its cone, and the Hardy function is the one along `coneSeq R`. Without a common cone the sentence is false:
  two tapes of `OrdK` of rank ω end at k+2^(k+1) and k+2^(k+1)+1 (**`run_two_seqs`** [Lean], `Gap7.lean`; since audit-8 `RoadCrossRootPlainWitRun`). The note of the lane has the hypothesis.

## (b) Unclear
- **U1** `run_strict` needs `Root P`; `run_lt` compares two tapes of one cone. **U2** `steps_small`: the counts 1, 2, 3, 6, 20, 135 are for the run in which every step raises k.
- **U3** `(u+v)[n] = u' + v[n]` is for a limit v.
- **U4** `rankW_least` in LOG: the seed is C = `coreBound` here (elsewhere "seed" is the tape of rank ε₀); the points must be larger than the coefficient, and in the first kind of step than c; "printable" is at the stage of the step.
- **U5** wide-reader: for `decWF` there is no `_eq`; it decides the same proposition, by `leafWBF_eq`.
- **U6** short-in-ordz: the undecided share was given as "many" in LOG and not at all in the claim. It is 7, 17, 20, 21 % of all tapes with 4, 5, 6, 7 rows and 16 % of the restricted list with 8. "5 and 7 are least in `OrdZ` up to the capped tapes" was too strong for that.
- **U7** the 8-row tape of rank ε_(ω^ω) was not marked as computation in LOG. **U8** "with the assembled blocks these are all leaves": only assembled blocks whose rank is an epsilon number, and leaves with a description.

## (c) Overtaken
O1 usable reader, class with `OrdW` and `OrdC` (625f42d). O2 leaves and classes not defined in the text (5eaadc6). O3 rule in words for written blocks (e5058ff). O4 plain-written on citations and running lanes (8dd472a). O5 guide page: 25 modules missing in the list, no rows for five lanes: four rows added. O6 upper bound for all steps (9cf16e6; that lane is not audited here).

## (d) The points to look at hardest
- **`fs_any`, "independent of the tape"**: all limit tapes of rank u in any chain cone `family epsStep i`. Not all tapes of `OrdK`: `two_seqs`. LOG, note and claim say this; the docstring in `OpsFund` does not (e).
- **`run_hardy`, `run_between`, what is counted**: `rstep t d`: rule 3 adds 1, rule 4 adds d, rules 2 and 5 add t. `run_hardy`: t = 0, any d. `run_between`: t = 0, d = 1, for a `Root P`, H n ≤ run < H (n+1), H the run with d = 0. With t = d = 1 the end is n plus the number of steps, and is not a function of the rank (`full_not_rank`).
- **`cone_system`, "any root"**: right. Every `Root R` (valid, stable, no deletion below, ranked) of rank ρ, all limits up to and including ρ. Different roots may give different sequences.
- **BO root**: `bo_ranks`, `bo_system`, `bo_runs`, `bo_steps` use of the rank only the library's `rank_bo`. No text says more.
- **`ordW_ranks`, `rankW_least`, `Pri`**: both are equivalences without hypothesis. `Pri` is a condition on ordinals with the stage; `pri_iff` gives its meaning. The note has all conditions, LOG had not (U4).
- **`rdF_eq`**: for every list of rows, valid or not, `rdF` and `rdX` return the same. No bound for the time is claimed.
- **short-in-ordz, computation marked**: yes, except U6 and U7. The runs with 4 to 7 rows were repeated here [computation]: 5 rows with caps 200, 5000 leave 671 undecided, 4 rows with 60000, 100000 leave 8, 6 and 7 rows with the default 90, 400 leave 65118 and 11321143, as in the table.
  For 5 rows, higher row caps up to 2000 change nothing at 5000 steps. The 8-row list was not repeated; its numbers were compared with `near8s.log`.

## (e) Comments in Lean modules to change: joined list of audit-6, plain-classes, plain-written and this audit
31 changes in 20 modules, 0 bad. Each old text occurs exactly once and lies in a comment. Nothing was changed. `scratch/comments7.py apply` makes the changes in one step; the modules and those that import them must then be built again.
Line numbers as of 9cf16e6. The items on the exposition's section numbers are for its present numbering.

| From | File `RoadCrossRoot…` | Line | Old | New |
|---|---|---|---|---|
| audit-6 | `WqoWnew` | 5 | # CROSS-ROOT: letters of any rank give new ranks | # CROSS-ROOT: letters from `BlkM` give ranks outside the recursive class and `OrdP` |
| audit-6 | `WqoWnew` | 12 | gives a new rank, for every attained description whose rank `ρ` is not a fixed point | gives a new rank, for every attained description `idx c` whose rank `ρ` is not a fixed point |
| audit-6 | `WqoWnew` | 250 | (exactly the descriptions that the recursive class does not take as letters). -/ | (exactly the descriptions that the recursive class does not take as letters; read off the definitions, no theorem). -/ |
| audit-6 | `OpsCone` | 321 | not conversely (`epsT_outP`). -/ | not conversely (`index_outP`). -/ |
| audit-6 | `OpsUnique` | 8 | * **`canonK P p`, for `p : OrdK P`**: the tape of the canonical name. | * **`canonK P p`, for `p : OrdK P`**: the tape of the canonical name, another choice than `canonZ`. |
| audit-6 | `OpsNamTape` | 10 | the literal sums and ω-pointers of the class have the canonical tapes of these operations. | the literal sums and ω-pointers, with stable left part (body) and parts in `OrdK`, have the canonical tapes of these operations. |
| plain-classes | `FastCone` | 215 | /-- The tapes that agree with `X` except for their last row. -/ | /-- Tapes that agree with `X` except for their last row, which has one of the seven shapes. The lawful ones are all among them (`mem_next`). -/ |
| plain-classes | `FastCone` | 299 | /-- The tapes that agree with `X` except for their last two rows. -/ | /-- Tapes that agree with `X` except for their last two rows, which have one of the seven shapes. The lawful ones are all among them (`mem_next2`). -/ |
| plain-classes | `FastWalk` | 10 | `4*(X.length+4)^5+2` steps. `totalW_calls` | `4*(X.length+4)^5+2` steps, from a state with the invariant `Inv` and with an oracle for the rank. `totalW_calls` |
| plain-classes | `FastWalk` | 330 | with every oracle for that rank and every fuel. -/ | with every oracle for that rank and every fuel, for `X` in the cone of the root and a state with the invariant `Inv`. -/ |
| plain-written | `PlainBlocks` | 5 | /-! # Assembled blocks and the joint class of section 3 of the exposition, as worded -/ | /-! # Assembled blocks (appendix C) and the joint class (section 3) of the exposition, as worded -/ |
| plain-written | `PlainLeaves` | 3 | /-! # The leaves and small blocks of section 2 of the exposition are assembled blocks -/ | /-! # Leaves given by their rows, and small blocks (appendix B of the exposition): assembled blocks, or read by `describe` -/ |
| plain-written | `PlainLeaves` | 20 | are the assembled blocks of section 3.** -/ | are the assembled blocks of appendix C.** -/ |
| plain-written | `PlainRead` | 4 | /-! # The two other kinds of leaves of section 2 of the exposition | /-! # The two other kinds of leaves of appendix B.5 of the exposition |
| plain-written | `PlainTrees` | 3 | /-! # Trees and words of section 2 of the exposition: the tables of rows and amounts | /-! # Trees and words of appendix B of the exposition: the tables of rows and amounts |
| audit-7 | `PlainRead` | 6 | the blocks that the older program `describe` reads | the blocks that the program `describe` reads |
| audit-7 | `PlainLevels` | 3 | of section 2 of the exposition, as worded | of appendix B.1 of the exposition, as worded |
| audit-7 | `PlainClasses` | 3 | of sections 3 and 4 of the exposition, with their blocks, as worded | of section 4 and appendix D of the exposition, with their blocks, as worded |
| audit-7 | `OpsFundSum` | 7 | that `v` does not absorb_part. | that `v` does not absorb. |
| audit-7 | `OpsFund` | 281 | /-- **The sequence depends on the ordinal only, and any limit tape of a chain cone gives it.** -/ | /-- **Any limit tape of rank `u` in a chain cone gives the sequence.** Limit tapes outside the chain cones can give others (`two_seqs`). -/ |
| audit-7 | `OpsConeRun` | 9 | * **`run_hardy`**: `runK 0 d P n` is `hO d` of the rank of `P`. | * **`run_hardy`**: for `P` in the cone of a root `R`, `runK 0 d P n` is `hO d` of the rank of `P` along the sequences `coneSeq R`. |
| audit-7 | `OpsConeRun` | 11 | **`run_lt`**: larger rank, larger from some counter on (`t = 0`). | **`run_lt`**: of two tapes in one cone the one of larger rank has the larger run from some counter on (`t = 0`). |
| audit-7 | `WqoXcls` | 5 | **`OrdP.toW`**: it contains `OrdP`. | **`ordP_ordW`**: it contains `OrdP`. |
| audit-7 | `WqoXleast` | 8 | from the seed on, for infinite such sums `c`; | from the seed on, for infinite such sums `c`, where `q` and `c` are smaller than the point; |
| audit-7 | `WqoXleast` | 9 | if `p` and `q` are printable at stage `i` (`Pri`). | if `p` and `q` are printable at stage `i` (`Pri`) and `q` is smaller than the point. |
| audit-7 | `WqoYwrd` | 5 | * `SpW`: a list of answers is right for the rows `S`, and complete for them. | * `SndW`: a list of answers is right for the rows `S`. `CmpW`: it is complete for them. |
| audit-7 | `WqoYwrd` | 6 | * **`wdB_spec`**: the readings of a word from right and complete readings of shorter rows are right and complete. | * **`wdB_snd`**: the readings of a word from right readings of shorter rows are right. (Complete: `wdB_cmp` in `WqoYcmp`.) |
| audit-7 | `WqoYwrd` | 7 | * `wdT_spec`: so are the readings from a table. | * The readings from a table: `wdT_spec` in `WqoYcmp`. |
| audit-7 | `WqoYcmp` | 6 | * **`wdF_spec`**, `wdT_spec`: the reader of words, with and without a table, is right and complete. | * **`wdF_snd`, `wdF_cmp`**, `wdT_spec`: the reader of words, without and with a table, is right and complete. |
| audit-7 | `UniqBack` | 16 | * **`joint_gap`**: the difference has no bound. | * **`joint_gap`**: a tape of `OrdZ` at least `n` rows shorter than every tape of the recursive class of its rank; that the class has one is not stated (true for `eps_joint`, by `class_ranks`). |
| audit-7 | `UniqBack` | 177 | /-- The difference between the two classes has no bound. -/ | /-- For every `n` a tape of `OrdZ` at least `n` rows shorter than every tape of the recursive class of its rank. That there is such a tape is not stated. -/ |

## (f) All claims
A claim that occurs in several texts of a lane is counted once, unless the texts differ. Comments in headers with a fault are in (e), not in the count.

| Source | Claims, with grade |
|---|---|
| name-parts: LOG, note, claim, headers | `leadP`, 0 for 0 m; its theorem `ord_leadP` W2; `indec_iff` m; `indec_pow` m; `parts_unique` m; `parts_length` m; `lt_cnt` m; `cnt_nsum` m; laws of `nsum` without hypotheses m; `add_le_nsum` m; `nsum_le_iff` m; `ord_nsum` with `hsum` defined there m; `hsum_lt` m; `indec_small` m; `ord_wmul`, `ord_lmulN` m; only parts below ω^ω change m; `ord_divW`, `ord_divN` m; `divW_unique` m; `divN_unique` for n ≠ 0 m; `divN_finite` m; `indecK_…` m; `partsK_spec`, `partsK_unique` m; `nsumK_…` m; `divWK_…`, `divNK_…` m; results canonical m; not covered m |
| fund-seq: LOG, note, claim, headers | `cone_total`, `limit_unique` in the cone of a root m; `tie_ends` m; `fs` total, `fs (u+1) n = u`, `fs 0 n = 0` m; `fs_lt` for u ≠ 0 m; `fs_strict`, `fs_lub`, `fs_sup` for limits m; `fs_any`: limit tapes of the rank in any chain cone m; not outside, `two_seqs` m; `bachmann` without hypothesis m; `bach_tape` for any root m; `fs_add` m; `fs_add_all` U3; `fs_add_le`, `fs_last` m; `fs_mulW`, `fs_mulW_iff` m; `fs_add_fails`, `fs_mulW_fails` at every n m; `down_all` m; `hardy`, `fast` total m; `hardy_strict`, `fast_strict` m; `hardy_lt`, `fast_lt` existence of the bound m; `hardy_add`, `hardy_add_all` m; `hardy_nsmul`, `hardy_mulW` for powers of ω m; `hardy_omega`, `hardy_powW` m; `fast_le_hardy` for finite k m; `fs_omW` m; not covered m |
| tape-hardy: LOG, note, claim, headers | the way of counting (`rstep`) m; `run_ends` for ranked tapes m; `run_base` for valid tapes m; `run_full` m; `run_sum` with its conditions m; `run_pointer` m; exact runs m; `steps_small` U2; `small_ranks` m; `FSys`, `hO_…`, `fO_…` m; `cone_system` for every `Root` and all limits up to its rank m; `seqT_same` in one cone m; `run_hardy` W3; `run_between` for every `Root`, what is counted m; `run_low` m; `run_strict`, `run_lt` U1; `run_prefix` m; `fastT_eq`, `fastT_lt` m; `coneSeq_fs`, `run_name`, `fastT_name` m; `steps_name` m; `full_not_rank` m; `run_ww` m; BO root: `bo_ranks`, `bo_system`, `bo_runs`, `bo_steps` use `BOPath.bo` and `rank_bo` of the library only m; no upper bound O6 |
| wide-class: LOG, note, claim, headers | `ordP_ordW` m; `decOrdW`, `ordW_ends` m; `valW_sound` on every tape m; `OrdW.found` m; `termW_all` m; terms, `att_back` m; `ordW_ranks` m; `att_iff`, `rankW_block`, `rankW_eps` m; `rankW_least` in the note m; the same in LOG U4; `Pri`, `pri_iff` m; `not_eps_closed` m; `RankW.add`, `.mul`, `.pow` m; `addW_spec`, `timW_spec`, `powW_spec` m; `opsW_canon` m; `cmpW_spec` m; `canonW_iff` m; `readW_iff` m; `canonW_old` m; `rankW_height`, `rankW_ordK` existence m; `stubP_out` m; `wideP_out` m; `selfT_outW`, `zr_outW` m; `ordW_ordC` m; `rank_chain` m; `leaf_out`, `out_of_run` m; no usable reader O1 |
| wide-reader: LOG, note, claim, headers | `rdF_iff` for every list of rows m; `rdF_eq` for every list of rows m; `wideT_rdF` m; `wdB_snd`, `wdB_cmp`, `blB_snd`, `blB_cmp` m; programs equal to the old ones U5; `runW_sound`, `runW_found`, `runW_iff` m; `valW_in` m; times and 48 pairs as in the logs m; `blkA_iff` m; `OrdC.toA`, `OrdW.toA` m; `decOrdA` m; `ordA_ranks`, `ordA_closed` existence m; `newA_spec` m; `cmpJ_spec` for a sound table m; `cmpJ_iff` m; not covered m |
| short-in-ordz: LOG, note, claim, header | `copies_joint` m; `class_floor` m; `digit_joint` m; `eps_joint` m; numbers of rows at ε₀ to ε₄ m; `seed_joint` m; `joint_gap` W1; the theorem does not name the tape of `half_nat` m; reduction marked [hand] m; search marked [computation] m; undecided share U6; 5 and 7 rows least "up to the capped tapes" U6; 8 rows for `ε_(ω^ω)`, class 9 U7; no lower bound m |
| plain-terms: LOG, note, claim, headers | `sum_rank`, `pointer_rank` m; `stable_iff`, `stable_self` on valid tapes m; `isolated_iff` m; `T_eq`, `names_eq`, `names_iff`, `H_lub` m; one solution of the clauses if G(0) > 0 m; `T_first` m; `assembled_iff` with ranks m; `joint_iff` m; `joint_answer`, `joint_right` m; `rows_…`, `amount_…` over the library's syntax m; `other_…` m; `row_isSome`, `row_rank` m; `leaf_iff`, `small_iff` m; leaves not defined in the text O2; `OrdK`, `OrdP`, `OrdC` not restated O2 |
| plain-classes: LOG, note, claim, headers | `classP_iff`, `classK_iff`, `classC_iff` m; `further_iff` with ranks m; `blocksP_iff`, `blocksC_iff` m; `classP_answer`, `classP_right`, `classP_compare` m; `classK_answer`, `classK_right`, `classK_compare` m; `classC_rank` m; the three searches m; `named_spec` m; `classC_compare`, `classC_compare_iff` m; `written_iff` m; `computed_iff`, `computed_rank` m; `leaves_iff` in the note m; the same in LOG and README U8; no rule in words O3; not covered m |
| plain-written: LOG, note, claim, header | `adds_iff` for the words of the library that are allowed m; `Adds.unique` m; `adds_closed`, `adds_first` m; `adds_example` m; `written_rank` m; `wrank_iff` m; not covered m; citations not checked, lanes not in the text O4 |
| `cross-root/README.md`, rows on these modules | rows on `Plain…` m; row on `UniqBack` W1; list of modules not in Main, and no rows for five lanes O5 |

## (g) Checks
- `scratch/Axioms7.lean`: every constant of the 36 modules uses at most propext, Classical.choice, Quot.sound; `#print axioms` for 233 main theorems, no error. No `sorry`, no `native_decide`. EXIT 0 (`Axioms7.log`).
- `scratch/Gap7.lean`: `gap_empty`, `class_eps`, `joint_gap_both`, `run_two_seqs`. EXIT 0, the same three axioms (`Gap7.log`).
- `scratch/names.py`: names in backticks that are not declared: W2, and in headers `OrdP.toW`, `SpW`, `wdB_spec`, `wdF_spec` (e).
- wide-reader: the log has the 48 pairs and 4 canonical tapes, all read back, slowest 25.3 s, as claimed. Logs compared, not run again.
- `EXPOSITION.md` does not cite `joint_gap`; its sentence on "no bound" is `shorter_outside`. Nothing to change there for this audit.

## (h) Corrections, old and new text (`scratch/fix7.py`)
- **W1** cross-root/LOG.md
  - old: The difference has no bound (`joint_gap`).
  - new: The difference has no bound: this follows from `eps_joint` and `class_ranks` (`joint_gap_both` in `audit-7/scratch/Gap7.lean` [Lean], not in the library). The statement of `joint_gap` does not say that the recursive class has a tape of the rank in question, and holds already at rank 1, where it has none.
- **W1** agents-2026-12-23/short-in-ordz/NOTE.md
  - old: - `joint_gap`: for every `n` there is a rank at which `OrdZ` has a stable tape at least `n` rows shorter than every tape of the recursive class.
  - new: - `joint_gap`: for every `n` there is a rank at which `OrdZ` has a stable tape at least `n` rows shorter than every tape of the recursive class. The statement does not say that the recursive class has a tape of this rank, and without that it is empty: it holds already at rank 1 (`gap_empty`). With such a tape it is `joint_gap_both`, from `eps_joint` and `class_ranks` (both in `../audit-7/scratch/Gap7.lean` [Lean], not in the library).
- **W1** _Inbox/gemini/logic-unity/claims/2026-12-23-0433-claude-opus56-short-in-ordz.md
  - old: `OrdZ` has shorter tapes than the recursive class, by any number of rows.
  - new: `OrdZ` has shorter tapes than the recursive class, by any number of rows (for this use `eps_joint` with `class_ranks`; `joint_gap` alone does not say that the class has a tape of the rank).
- **W1** cross-root/README.md
  - old: `UniqBack` (`eps_joint`, `joint_gap`): `OrdZ` has shorter tapes for every rank `ε_n`, `n ≥ 1`, and for `ε₀` (`seed_joint`), and the difference has no bound.
  - new: `UniqBack` (`eps_joint`): `OrdZ` has shorter tapes for every rank `ε_n`, `n ≥ 1`, and for `ε₀` (`seed_joint`); by `eps_joint` the difference has no bound (`joint_gap` does not say that the class has a tape of its rank).
- **W2** agents-2026-12-23/name-parts/NOTE.md
  - old: `ord_leadP`; 0 for 0.
  - new: `ord_headP`; 0 for 0.
- **W3** cross-root/LOG.md
  - old: If only rule 3 raises k, it ends exactly at the Hardy function of the rank (`run_hardy`; on the chain cones the `hardy` of the names, `run_name`);
  - new: For a tape in the cone of a `Root`, with the Hardy functions along the sequences of this cone: if only rule 3 raises k, the run ends exactly at the Hardy function of the rank (`run_hardy`; on the chain cones the `hardy` of the names, `run_name`; without a common cone the end does not depend on the rank alone, already at ω: `run_two_seqs` in `audit-7/scratch/Gap7.lean` [Lean], not in the library);
- **W3** _Inbox/gemini/logic-unity/claims/2026-12-23-0545-claude-opus56-tape-hardy.md
  - old: the run of a tape ends exactly at the Hardy function if only rule 3 raises the counter,
  - new: the run of a tape in the cone of a `Root` ends exactly at the Hardy function of this cone if only rule 3 raises the counter,
- **U1** cross-root/LOG.md
  - old: Runs increase strictly in the counter for every way of counting (`run_strict`), and in the first two ways a tape of larger rank runs longer from some counter on (`run_lt`).
  - new: Runs of a `Root` increase strictly in the counter for every way of counting (`run_strict`), and in the first two ways, of two tapes in one cone the one of larger rank runs longer from some counter on (`run_lt`).
- **U2** cross-root/LOG.md
  - old: the tapes named there take 1, 2, 3, 6, 20, 135 steps from k = 0 (`steps_small`).
  - new: the tapes named there take 1, 2, 3, 6, 20, 135 steps from k = 0 if every step raises k (`steps_small`).
- **U3** cross-root/LOG.md
  - old: Sums: `(u+v)[n] = u' + v[n]`, with
  - new: Sums, for a limit `v`: `(u+v)[n] = u' + v[n]`, with
- **U4** cross-root/LOG.md
  - old: and they are the least set with 0, ω and the seed that is closed
  - new: and they are the least set with 0, ω and the seed C = `coreBound` that is closed
- **U4** cross-root/LOG.md
  - old: infinite such `c` as points of steps with position and coefficient in the set, epsilon numbers from the seed on; and the first point of a step with printable position and coefficient.
  - new: infinite such `c` as points of steps with position and coefficient in the set, epsilon numbers from the seed on; and the first point of a step with position and coefficient printable at its stage (`Pri`). In both point steps the coefficient, and in the first also `c`, must be smaller than the point.
- **U5** cross-root/LOG.md
  - old: are written with it and proved equal to the old ones; `runW`
  - new: are written with it and proved equal to the old ones (for the decision: the leaf tests are equal, `leafWBF_eq`); `runW`
- **U5** agents-2026-12-23/wide-reader/NOTE.md
  - old: - `decWF`, `valWF`, `termWF`, `canonWF`, `cmpWF`, `addWF`, `timWF`, `powWF`, `readWF`: the programs of `wide-class` with `rdF`; each is proved equal to the old one (`…_eq`).
  - new: - `valWF`, `termWF`, `canonWF`, `cmpWF`, `addWF`, `timWF`, `powWF`, `readWF`: the programs of `wide-class` with `rdF`; each is proved equal to the old one (`…_eq`). `decWF`: the decision with the new leaf test, which equals the old one (`leafWBF_eq`).
- **U6** cross-root/LOG.md
  - old: Search [computation; reduction by hand; many tapes stay undecided at the caps]:
  - new: Search [computation; reduction by hand; undecided at the caps: 8 of 112 tapes with 4 rows, 17 % with 5, 20 % with 6, 21 % with 7, 16 % of the list with 8]:
- **U6** agents-2026-12-23/short-in-ordz/NOTE.md
  - old: For `ε₀` and `ε₁` all shorter tapes were listed, so 5 and 7 are least in `OrdZ` up to the capped tapes.
  - new: For `ε₀` and `ε₁` all shorter tapes were listed: no decided one is in `OrdZ` with this rank. This does not show that 5 and 7 are least, since 8 of the 112 tapes with 4 rows, 17 % with 5 rows and 20 % with 6 rows are undecided.
- **U6** agents-2026-12-23/short-in-ordz/NOTE.md
  - old: `near.cpp` lists valid tapes and follows deletion and M calls to a limit tape. Tapes over a cap are **undecided**.
  - new: `near.cpp` lists valid tapes and follows deletion and M calls to a limit tape. Tapes over a cap are **undecided**: 7 % of the tapes with 4 rows, 17 % with 5, 20 % with 6, 21 % with 7, 16 % of the list with 8. The caps (rows, steps) are not the same in all lines of the table: 4 rows 60000, 100000; 5 rows 200, 5000; 6 and 7 rows 90, 400 (the default); 8 rows 60, 200.
- **U6** _Inbox/gemini/logic-unity/claims/2026-12-23-0433-claude-opus56-short-in-ordz.md
  - old: Search [computation]: nothing shorter than 5, 7, 9, 9, 11 rows found at ranks ε₀ to ε₄; rank ε_(ω^ω) with 8 rows (class 9).
  - new: Search [computation; reduction by hand; 7 to 21 % of the listed tapes undecided, and from 8 rows on only restricted lists]: nothing shorter than 5, 7, 9, 9, 11 rows found at ranks ε₀ to ε₄; rank ε_(ω^ω) with 8 rows (class 9).
- **U7** cross-root/LOG.md
  - old: New: a tape of `OrdZ` of rank `ε_(ω^ω)` with 8 rows (class 9), where
  - new: New [computation, tape tool]: a tape of `OrdZ` of rank `ε_(ω^ω)` with 8 rows (class 9), where
- **U8** cross-root/LOG.md
  - old: and with the assembled blocks these are all leaves (`leaves_iff`).
  - new: and with the assembled blocks whose rank is an epsilon number these are all leaves with a description (`leaves_iff`).
- **U8** cross-root/README.md
  - old: `leaves_iff`: together with the assembled blocks these are all leaves;
  - new: `leaves_iff`: together with the assembled blocks whose rank is an epsilon number these are all leaves with a description;
- **O1** cross-root/LOG.md
  - old: Not covered: a usable reader (the programs read wide blocks with `rdX`, a finite search that was not run), a class with both `OrdW` and `OrdC`, a program from
  - new: Not covered: a usable reader (the programs read wide blocks with `rdX`, a finite search that was not run) and a class with both `OrdW` and `OrdC` (both done later, 625f42d: `rdF`, `OrdA`), a program from
- **O1** agents-2026-12-23/wide-class/NOTE.md
  - old: They prove decidability; they are not usable programs and were not run.**
  - new: They prove decidability; they are not usable programs and were not run.** (Since 625f42d there are equal programs that run, `../wide-reader/NOTE.md`.)
- **O1** _Inbox/gemini/logic-unity/claims/2026-12-23-0512-claude-opus56-wide-class.md
  - old: No usable reader for wide blocks.
  - new: No usable reader for wide blocks (done later in wide-reader, 625f42d).
- **O2** cross-root/LOG.md
  - old: except those read by `describe` and the `src` leaves, which the text does not define.
  - new: except those read by `describe` and the `src` leaves, which the text did not define then (it does since 5eaadc6, `leaves_iff`).
- **O2** agents-2026-12-23/plain-terms/NOTE.md
  - old: **Not covered.**
  - new: **Not covered.** (Since 5eaadc6 the two kinds of leaves and the classes `OrdP`, `OrdK`, `OrdC` are defined in the text and in Lean: `../plain-classes/NOTE.md`.)
- **O2** _Inbox/gemini/logic-unity/claims/2026-12-23-0515-claude-opus56-plain-terms.md
  - old: `OrdK`, `OrdP`, `OrdC` not restated.
  - new: `OrdK`, `OrdP`, `OrdC` not restated (the last two points were done later in plain-classes, 5eaadc6).
- **O3** cross-root/LOG.md
  - old: bounds for k, a rule in words for the rank of a block read by `describe`.
  - new: bounds for k, a rule in words for the rank of a block read by `describe` (done later, e5058ff: `written_rank`).
- **O3** agents-2026-12-23/plain-classes/NOTE.md
  - old: - The rank of a written block is not given by a rule in words, only that it is the value of the description from `describe`.
  - new: - The rank of a written block is not given by a rule in words, only that it is the value of the description from `describe`. (Done since: `../plain-written/NOTE.md`.)
- **O4** agents-2026-12-23/plain-written/NOTE.md
  - old: the 17 others are older citations from other modules and were not checked again.
  - new: the 17 others are older citations from other modules and were not checked again (they were in `../exposition-review-2`: all exist and match the text).
- **O4** agents-2026-12-23/plain-written/NOTE.md
  - old: - Lanes that were running (wide-reader, tape-hardy, census, short-in-ordz) are not in the text.
  - new: - Lanes that were running (wide-reader, tape-hardy, census, short-in-ordz) are not in the text. (The first two are since 8dd472a.)
- **O5** cross-root/README.md
  - old: `Ops{Block,Class,Closed,Place,Tab,Facts,Cone,Unique,Names,Meet,New,Nam,Law,NamTape}`. This page
  - new: `Ops{Block,Class,Closed,Place,Tab,Facts,Cone,Unique,Names,Meet,New,Nam,Law,NamTape,Part,Nsum,Quot,PartTape}`, on sequences, Hardy functions and runs, `Ops{Fund,FundSum,Hardy,FundEx,Sys,Run,ConeRun,RunName}`, and on `OrdW` and `OrdA`, `WqoX{ar,cls,ops,least,low,fast,out}`, `WqoY{prog,wrd,cmp,blk,run,all}`. This page
- **O5** cross-root/README.md
  - old: | What lies in `JointInput WideZ` but not in `OrdZ`? |
  - new: | Additive parts, natural sum, left multiplication and division by ω and by n > 0, on canonical names and on tapes of `OrdK` | `OpsPart` (`parts_unique`, `lt_cnt`), `OpsNsum` (`ord_nsum`), `OpsQuot` (`divW_unique`, `divN_unique`), on tapes with a proof of `OrdK P`: `OpsPartTape` (`partsK_unique`, `nsumK_spec`) | | | What are the fundamental sequences of names, and the Hardy and fast-growing functions along them? | `OpsFund` (`fs_strict`, `fs_lub`, `bachmann`; `fs_any`: every limit tape of the rank in a chain cone gives the same sequence, not every tape of `OrdK`: `two_seqs` in `OpsFundEx`), sums in `OpsFundSum` (`fs_add`, `fs_add_all`), `OpsHardy` (`hardy_strict`, `hardy_lt`, `hardy_add`, `fast_lt`) | | | The same on tapes in the cone of any root, and how long does a tape run? | `OpsConeRun` (`cone_system`, `run_hardy`, `run_between`, `run_lt`), over the systems of sequences in `OpsSys`; `OpsRun` (`run_ends` for every ranked tape, `run_sum`, `steps_small`); for the chain cones and the BO root `OpsRunName` (`run_name`, `steps_name`, `full_not_rank`, `bo_runs`) | | | Is there a class over the wider blocks, and one that also contains `OrdC`? | `OrdW` in `WqoXcls`; it contains `OrdP` (`ordP_ordW`). Its ranks: `WqoXops` (`ordW_ranks`), as a least set `WqoXleast` (`rankW_least`), all of them ranks of `OrdK`: `WqoXlow` (`rankW_ordK`, existence). Arithmetic without a condition, comparison, canonical tapes: `WqoXops`. Neither of `OrdW`, `OrdC` contains the other: `WqoXout` (`ordW_ordC`). Programs that run: `WqoYrun` (`runW_iff`). `OrdA` in `WqoYall` contains both (`ordA_ranks`, `newA_spec`) | | | What lies in `JointInput WideZ` but not in `OrdZ`? |
- **O6** cross-root/LOG.md
  - old: Not covered: an upper bound for the number of all steps, programs for the bounds in the domination theorems.
  - new: Not covered: an upper bound for the number of all steps (since 9cf16e6 there is one, explicit in the chain cones), programs for the bounds in the domination theorems.
- **O6** agents-2026-12-23/tape-hardy/NOTE.md
  - old: - An upper bound for the number of all steps; `run_lt` for `t = 1`.
  - new: - An upper bound for the number of all steps (since 9cf16e6: `../slow-growing/NOTE.md`); `run_lt` for `t = 1`.
