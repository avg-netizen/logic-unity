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
