# CROSS-ROOT: eighth audit: can the hypotheses hold, and are the witnesses more than trivial?

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-audit-8`. **CROSS-ROOT itself stays open.**
Part 1: the fault of `joint_gap`, searched for in the main theorems of 22 and 23 December. Read: the statements (not the proofs) of the 1431 theorems in 345 modules that LOG since 22 December, the guide page, the exposition or a module header name (`scratch/cited.py`, `cited.txt`), with the 52 of `RoadCrossRootMain*` among them.
Asked of each: can all hypotheses hold together; is an existential statement true for a trivial reason (rank 0 or 1, empty list, a class without a tape of the rank, `N` with nothing left); does "for all Q in the class" range over something.
Part 2: 9cf16e6 (slow-growing). The lanes that ended after this audit began (new-saving, census) are not audited; of new-saving only `Saves` and `tower_gap` were read for the same fault: they state the tape of the class, no fault.

**Result.** No main theorem has hypotheses that contradict each other. One more fault of the kind of `joint_gap`: `shorter_outside`, with its older form `gap_unbounded`. The intended statement is true and now proved (`shorter_both`). Some hypotheses had no witness in the library; witnesses are proved. One old class of a limit program, `ReaderClosing`, has no known member. In slow-growing one sentence was wrong.

## (a) Weak or empty statements
- **W1 `shorter_outside`** (one of the 52; exposition, two places; LOG; guide page): "every tape of the class of rank ε_(2m) has at least 4m+6 rows, so the difference has no bound". The theorem does not say that the class has a tape of this rank. **`gap_unbounded`**, `half_nat`, `seed_shorter` compare with the length of `stem ++ tapeS (.low f)` and do not say that this tape is in the class with this rank.
  True and proved: **`class_least`** (for f < ω^ω this tape is in the class, has rank ε_f, and none of the class with this rank is shorter) and **`shorter_both`** (2m+7 rows outside, a tape of the class with exactly 4m+6, none with fewer). The texts now cite them. `class_least` also gives the tape missing in `eps_joint`, `digit_joint` and `seed_joint`, whose "the class needs" is a lower bound.
- **`joint_gap`** (audit-7): `gap_empty`, `joint_gap_both` are now in `RoadCrossRootUniqGap`, with `joint_gap_least` (compared with a shortest tape of the class); `run_two_seqs` is in `RoadCrossRootPlainWitRun`.
- **`reader_law`** (`LimitTwin`, class `ReaderClosing`): no member of the class is known, so the law may say nothing. `IncReader` says so already; over the self-position bases these tapes are composite inputs (`reader_composite`) and need no such law. **`index_law`, `expr_law`** (`IndexClosing`, `ExprClosing`): no member is shown in the library either; not settled here. The later classes for the same shapes, `IndexG` and `ExprG`, have members.
- **Conditional by design**, and written so: `translator_of_primes`, `translator_rest*`, `limitLaw_of_rest*`: the hypothesis is the open problem.
- **Existence only**, and written so: `stretch_bound`, `run_upper_ex`, `slow_rows_ex`, the `N` in `gO_lt`, `slow_lt`, `slowT_lt`, `run_lt`, `hardy_lt`, `fast_lt`. The `N` is not trivial: the inequality holds for all n from N on.

## (b) Hypotheses and their witnesses
| Hypothesis, or case | Used in | Witness |
|---|---|---|
| attained description `idx c` with ε_ρ ≠ ρ | `letter_new` | **new**: `above_seed` (ρ = ε_(C+ω^f), every f with 0 < f < ε₀), `letter_new_ex` |
| third case, y an attained epsilon number above x ≥ `powerLimit` | `power_rank`, `pow_rank_big` | **new**: `large_power_ex` (C^y = y) |
| second case, x ≥ `powerLimit` | `product_rank`, `mul_rank_iff` | **new**: `large_product_ex` (C·y = y, both factors large); that it can fail: `square_leaves` |
| clauses `point` and `first` of `CloW` | `rankW_least` | **new**: `point_ex`, `first_ex` (p = q = C, every stage) |
| targets in `ClosingG`, `TwiceClosing`, `IndexG`, `EpsG`, `InnerG`, `EpsC`, `InnerC`, `InnerW`, `SelfClosing` | laws of the limit programs | **new**: `closingG_ex`, `twice_ex`, `indexG_ex`, `epsG_ex`, `innerG_ex`, `epsC_ex`, `innerC_ex`, `innerW_ex`, `self_ex` |
| targets in `ExprG`, `SameG`, `FixG`, `WordG`, `AllW` | the same | `expr_first`; `same_first` + `sameG_names`; `fixed_raise` + `fixG_names`; `word_first` + `wordG_names`; `one_function_law`; hence `AllWB`, `ParsedW` (`allW_bounded`, `parsed_of_class`) |
| `SymIn`, `GenIn`, `MixIn`, `PtrBase`, `TreeIn`, gap tapes | readers and joint classes | `twice_sym`, `deep_gen`, `mixE_target`, `ptrE_read`, `nestT_target`, `gap_outside` |
| `Jumps T F` | cones, `family_least`, `named_iff` | `epsilon_jump`, `dBase_jump` |
| `Root R`, tape in its cone | runs, Hardy and slow-growing functions | `rootAt`; `bo_system` for the BO root |
| `Ranked P` in "the search ends" | `ordZ_search_ends`, `ordP_ends`, `ordK_search_ends` | every tape of the classes; a ranked tape outside `OrdZ`: `path_outside` |
| `Supported`, `RulesOk`, `AtomsOk` | tables, `Bases*` | `dList_ok`; `zetaRules_ok`; `noteTab_ok`, `posTab_ok`, `runTab_ok`, `zetaAtoms_ok`, `tabS_ok`; `fullTab_exists` |
| `Oracle`, `Inv` | bounds of the walk, `totalW_calls` | met in the reader: `digC_steps`, `digitsOf_enough`, `digitsAt_halts` |
| `IsLevels`, `IsStages`, `famT` described | `levels_unique`, `stages_eq`, `hi_each` | `sec_levels`, `stages_exist`, `famT_desc` |
| σ bounds the stretches | `run_upper` | `stretch_bound`; explicit in the chain cones, `stretch_chain` |
| g n + c ≤ F_3 (n+c) | `hG_fO` | `chainG_le` |
| tape of rank ε_f, f < ω^ω, shorter than the class needs | `short_outside`, `short_not_class` | `half_nat`, `seed_shorter`; `low_save` |
| block of rank below C as position or coefficient | `small_parts_outside`, `describable_iff` | right-hand side true: position and coefficient the seed. No instance with a small block is stated in the library; a leaf block has rank 1 |
Statements "new", "shorter", "larger", "strict" with a named example and its rank (`rows_not_value`, `rows_not_rank`, `full_not_rank`, `two_seqs`, `low_new`, `many_new`, `not_closed`, `newT_spec`, `newA_spec`, `wideP_out`, `rank_chain`, `closure_larger`, `general_larger`, `joint_not_ordZ` and others): the examples have a rank and are in or outside the class as said. Equivalences for the classes (`*_iff`, `*_ranks`) have no hypothesis.

## (c) slow-growing (9cf16e6)
80 claims in LOG, note and claim file: 75 match, 2 are wrong (one point), 3 unclear. Module headers: all match but `OpsSlowEx` (e). README had no row (added). EXPOSITION said that no upper bound is proved for the run in which every step counts: overtaken, corrected (O1).
- **W2 "with equality at rank ω"** (LOG; note, section 2): `rows_omega` is about one tape, the ω-pointer of a single leaf. For every tape of rank ω it is false: **`rows_omega_strict`** [Lean, new]: the ω-pointer of a body with three rows and rank 4 has rank ω, its call n has 3·2^(n+1)+2 rows, its value is 4·2^(n+1).
- **U1** note, runs: the largest rows/L² is 0.333, not 0.34. **U2** `rows_square`, `rows_ww` are about the tapes `tapW2` and `wwT`, not about every tape of rank ω² or ω^ω.
- Looked at hardest: `rows_le_slow`, `rows_call`: every root, every n, `rows_call` for limit tapes (only they have a call n). `slowT_eq`: along the sequences of the cone; without a common cone values can differ at one rank. `run_upper`: σ is monotone, m ≤ σ m, and must bound counter and rows after the stretch for every tape of the cone; it exists. `run_chain_name`: x ≥ ω, chain cones, both bounds for the run with t = d = 1.
- Repeated here [computation]: `w3.py`: 157 tapes, 37 with G(0), ratio 0.8; `w1.py`: 13 steps at 13 rows, 16 at 16. As in the note but for U1.

## (d) New modules
`RoadCrossRootUniqGap`, `RoadCrossRootPlainWit`, `RoadCrossRootPlainWitRun`, `RoadCrossRootPlainWitLimit`, `RoadCrossRootPlainWitSlow`.

## (e) Comments in Lean modules to change
Seven new entries. The joined list is now `scratch/comments8.py` (38 changes in 23 modules, `check`: 0 bad; it contains the 31 of `comments7.py`). Nothing was changed in the modules; `apply` makes the changes, then the modules and those that import them must be built again.
| From | File `RoadCrossRoot…` | Line | Old | New |
|---|---|---|---|---|
| audit-8 | `MainClass` | 60 | and every tape of the class with this rank has at least `4m+6` rows. So the difference has no bound. | and every tape of the class with this rank has at least `4m+6` rows. That the class has one, with exactly `4m+6` rows, is `shorter_both` in `RoadCrossRootUniqGap`; so the difference has no bound. |
| audit-8 | `UniqHalf` | 176 | /-- The saving is not bounded. -/ | /-- Against the length of `stem ++ tapeS (.low f)` the saving is not bounded. This is the least length in the class: `class_least` in `RoadCrossRootUniqGap`. -/ |
| audit-8 | `OpsSlowEx` | 8 | * **`rows_omega`**: at rank ω equality holds for every `n`. `rows_square`: at rank ω² call `n` | * **`rows_omega`**: for `tapW`, of rank ω, equality holds for every `n`; not for every tape of rank ω. `rows_square`: for `tapW2`, of rank ω², call `n` |
| audit-8 | `OpsSlowEx` | 8 | **`rows_ww`**: at rank ω^ω, with | **`rows_ww`**: for `wwT`, of rank ω^ω, with |
| audit-8 | `OpsSlowEx` | 37 | /-- **At rank ω the bound is attained** for every `n`: | /-- **At one tape of rank ω the bound is attained** for every `n`: |
| audit-8 | `OpsSlowEx` | 43 | /-- At rank ω²: `2·2^(n+1)+2` rows | /-- At one tape of rank ω²: `2·2^(n+1)+2` rows |
| audit-8 | `OpsSlowEx` | 51 | /-- **At rank ω^ω**: with | /-- **At one tape of rank ω^ω**: with |

## (f) Checks
- `tools/build.sh`: the five new modules built in the official folder, EXIT 0 (`scratch/build8.log`, `build8b.log`: summary in `build-summary.log`).
- `scratch/Axioms8.lean`: every constant of the five new and the six audited modules uses at most propext, Classical.choice, Quot.sound. No `sorry`, no `native_decide`.
- `scratch/names8.py`: every theorem name in the texts of slow-growing and in the new headers is declared.
- Not done: proofs were not read; the statements of modules that no text names were not read; older lanes before 22 December were not searched.

## (g) Corrections, old and new text (`scratch/fix8.py`)
- **C1** cross-root/LOG.md
  - old: (`joint_gap_both` in `audit-7/scratch/Gap7.lean` [Lean], not in the library)
  - new: (`joint_gap_both` in `RoadCrossRootUniqGap`)
- **C1** cross-root/LOG.md
  - old: (`joint_gap_both`, `audit-7/scratch/Gap7.lean` [Lean], not in the library)
  - new: (`joint_gap_both`, now in `RoadCrossRootUniqGap`)
- **C1** cross-root/LOG.md
  - old: (`run_two_seqs`, same file)
  - new: (`run_two_seqs`, now in `RoadCrossRootPlainWitRun`)
- **C1** cross-root/LOG.md
  - old: `run_two_seqs` in `audit-7/scratch/Gap7.lean` [Lean], not in the library
  - new: `run_two_seqs` in `RoadCrossRootPlainWitRun`
- **C1** agents-2026-12-23/short-in-ordz/NOTE.md
  - old: (both in `../audit-7/scratch/Gap7.lean` [Lean], not in the library)
  - new: (both in `RoadCrossRootUniqGap`)
- **C1** _Inbox/gemini/logic-unity/claims/2026-12-23-0433-claude-opus56-short-in-ordz.md
  - old: (for this use `eps_joint` with `class_ranks`; `joint_gap` alone
  - new: (`joint_gap_both` in `RoadCrossRootUniqGap`; `joint_gap` alone
- **C1** agents-2026-12-23/audit-7/NOTE.md
  - old: Both in `scratch/Gap7.lean`, three usual axioms, not in the library.
  - new: Both in `scratch/Gap7.lean`, three usual axioms; since audit-8 in the library, `RoadCrossRootUniqGap`.
- **C1** agents-2026-12-23/audit-7/NOTE.md
  - old: (**`run_two_seqs`** [Lean], `Gap7.lean`)
  - new: (**`run_two_seqs`** [Lean], `Gap7.lean`; since audit-8 `RoadCrossRootPlainWitRun`)
- **C1** _Inbox/gemini/logic-unity/claims/2026-12-23-0615-claude-opus56-audit-7.md
  - old: in `audit-7/scratch/Gap7.lean` [Lean], not in the library
  - new: in `audit-7/scratch/Gap7.lean` [Lean], since audit-8 in `RoadCrossRootUniqGap`
- **W1** cross-root/LOG.md
  - old: and the saving has no bound (`gap_unbounded`)
  - new: and the saving has no bound (`shorter_both` in `RoadCrossRootUniqGap`: the class has a tape of this rank with exactly `4m+6` rows; `gap_unbounded` and `shorter_outside` do not say that the class has a tape of the rank)
- **W1** agents-2026-12-23/shortest-beyond/NOTE.md
  - old: `gap_unbounded`: the saving has no bound.
  - new: `gap_unbounded`: against the length of `stem ++ tapeS (.low f)` the saving has no bound. That this tape is a shortest one of the class at its rank is `class_least` in `RoadCrossRootUniqGap`; both together: `shorter_both`.
- **W1** cross-root/EXPOSITION.md
  - old: for other ranks the difference has no bound [`shorter_outside`; appendix B.8]
  - new: for other ranks the difference has no bound [`shorter_both`; appendix B.8]
- **W1** cross-root/EXPOSITION.md
  - old: while every tape of the class with this rank has at least 4m+6 [`half_nat`, `shorter_outside`].
  - new: while a shortest tape of the class with this rank has 4m+6 [`half_nat`, `shorter_both`].
- **W1** cross-root/README.md
  - old: by `eps_joint` the difference has no bound (`joint_gap` does not say that the class has a tape of its rank).
  - new: `UniqGap`: with a tape of the class at the same rank, the difference has no bound (`shorter_both` for all valid tapes, `joint_gap_both` for `OrdZ`); `class_least`: the least number of rows in the class occurs.
- **W2** cross-root/LOG.md
  - old: with equality at rank ω; there is no equation:
  - new: with equality for the ω-pointer of one leaf (`rows_omega`), not for every tape of rank ω (`rows_omega_strict` in `RoadCrossRootPlainWitSlow`: `3·2^(n+1)+2` rows, value `4·2^(n+1)`); there is no equation:
- **W2** agents-2026-12-23/slow-growing/NOTE.md
  - old: - `rows_omega`: equality for all `n` at rank ω. `rows_square`: ω², `2·2^(n+1)+2` rows, value `(2^(n+1))²`. **`rows_ww`**: ω^ω, with
  - new: - `rows_omega`: equality for all `n` for one tape of rank ω, the ω-pointer of a leaf; not for every tape of rank ω (`rows_omega_strict`, eighth audit). `rows_square`: `tapW2` of rank ω², `2·2^(n+1)+2` rows, value `(2^(n+1))²`. **`rows_ww`**: `wwT` of rank ω^ω, with
- **U1** agents-2026-12-23/slow-growing/NOTE.md
  - old: the largest rows/L² was 0.34
  - new: the largest rows/L² was 0.33
- **O1** cross-root/EXPOSITION.md
  - old: It is not determined by the rank [`full_not_rank`], and no upper bound is proved.
  - new: It is not determined by the rank [`full_not_rank`]. In the chain cones, for ranks from ω on, it is below a value of the fast-growing function of the same rank [`run_chain_name`]; for other roots only the existence of an upper bound is proved [`run_upper_ex`].
- **O2** cross-root/README.md
  - old: not the tool, `UniqBack`,
  - new: not the tool, `UniqBack`, `UniqGap`,
- **O2** cross-root/README.md
  - old: Written,Classes,Answers}`, the modules
  - new: Written,Classes,Answers,Wit,WitRun,WitLimit,WitSlow}`, the modules
- **O2** cross-root/README.md
  - old: `Ops{Fund,FundSum,Hardy,FundEx,Sys,Run,ConeRun,RunName}`, and
  - new: `Ops{Fund,FundSum,Hardy,FundEx,Sys,Run,ConeRun,RunName,Slow,SlowName,Upper,Stretch,ChainRun,SlowEx}`, and
- **O2** cross-root/README.md
  - old: | Is there a class over the wider blocks, and one that also contains `OrdC`? |
  - new: | Slow-growing functions, the rows of the calls, and an upper bound for a run in which every step counts | `OpsSlow` (`gO_lt`, `slowT_eq`, `rows_le_slow`, `rows_call`), on names `OpsSlowName` (`slow_add`, `slow_mulW`), examples `OpsSlowEx` (`rows_not_value`) and `PlainWitSlow`; for any root relative to a bound for stretches `OpsUpper` (`run_upper`), explicit in the chain cones `OpsStretch`, `OpsChainRun` (`stretch_chain`, `run_chain_name`) | | | Can the hypotheses of these theorems hold, and are the witnesses more than trivial? | `PlainWit` (`above_seed`: attained ranks for `letter_new`, `large_power_ex`, `large_product_ex`), `PlainWitLimit` (targets in the classes of the limit programs), `PlainWitRun` (`run_two_seqs`); table in `lanes/main/agents-2026-12-23/audit-8/NOTE.md` | | | Is there a class over the wider blocks, and one that also contains `OrdC`? |
