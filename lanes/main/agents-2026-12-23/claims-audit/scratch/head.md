# CROSS-ROOT: audit of the roadmap row against the Lean statements

22/23 December 2026, Claude (Opus 5.6), subagent. Claim `2026-12-22-2346-claude-opus56-claims-audit`. Reading and checking only, no new mathematics.
`ROADMAP.md` was not edited. State audited: commit `52a723f`.

## Method and limits

- The row's bold paragraphs of 22 December are grouped into 38 entries. For each, `scratch/stmts.py` finds the 210 cited names in the modules of that entry and prints the
  statements; I read these and, where the wording depends on them, the definitions of the classes.
- **Existence:** 209 of the 210 names are in the source. The other one, `both_exec`, is named by the row itself as removed.
- **Axioms:** `scratch/Audit.lean`, run with `check.sh`, exit 0: 213 names (185 cited, 28 supporting) use at most `propext`, `Classical.choice`, `Quot.sound`
  (`scratch/audit-out.txt`). `mstar` uses none; `mstar_times`, `canon_sub`, `nameFor`, `nameFor_sound`, `digitsOf`, `timesOmegaR`, `addR`, `backR` use two.
- **Not checked by me:** 24 cited names in nine modules with no `.olean` in the mirror (`scratch/audit-skipped.txt`): `WalkRun`, `WalkExec`, `WalkHalt`, `WalkNormal`, `WalkNormalRun`,
  `WalkLimitRun`, `WalkNameRun`, `WalkParseRun`, `WalkNameQRun`. I read their statements. The lane's recorded build logs list only the standard axioms for 23 of them; `qiNormalizeC`, a definition, has no
  list of its own there. Two uncited-name modules, `WalkAllRun` and `DigitsRun`, and `ComposeRRun` also have no `.olean` in the mirror; read only.
- No `sorry`, `native_decide`, `admit` or `axiom` occurs as a word in any `RoadCrossRoot*` or `DotCrossRoot*` source.
- The `Gen…Same` modules were audited through the short-name copies. Their sources equal the library files up to the import lines; for many the compiled copy is a few minutes older than the
  installed file, so this is evidence from equal text, not from the library build. The mirror files of `DotCrossRoot*` differ in bytes from the library build; I did not look for the reason.
- Items graded [computation] were not rerun, and timings and step counts not in a theorem were not checked. Dot's and Gemini's inbox modules were not checked.

Verdicts: **matches**; **needs a hypothesis** (true with a condition the row leaves out); **overstated** (the row says more than the theorem). C1–C28 are the corrections in (b).

## (a) Entries

| # | entry | theorems | verdict |
|---|---|---|---|
| 1 | The limit rule, 01:27 | `missed_outside`, `transFirst_missed`, `limit_split`, `limit_classified`, `self_law`, `all_law5`, `limitLaw_of_rest5`, `SegE.close`, `inc_omega` | matches |
|   |   | `closingG_led`, `closingG_chain`, `inner_close` | needs a hypothesis: levels, composite base (C1); ε-step only (C2) |
| 2 | Obstruction removed, 01:58 | `window_exists`, `named_ready`, `spend_total`, `run_move` (Codex's modules `Window`, `Indices`, `Feedback`, `Origin`), `omega_chain`, `step_increment_named` | matches |
|   |   | `increment_named`, `step_spend` | needs a hypothesis (C3, C4) |
| 3 | Two clauses | `exprG_law`, `exprG_names`, `expr_first`, `indexG_law`, `eps_words_named`, `inner_named`, `all_law7`, `limitLaw_of_rest7` | matches |
|   |   | "laws on syntactic classes": `ExprG`, `IndexG`; `exprG_led`, `indexG_led` | **overstated**: the classes contain rank and composite-input conditions (C5) |
| 4 | Round 2, 02:28 | `snoc_not_mixed`, `nameHead_hits`, `same_rank`, `sameG_law`, `head_fixed`, `fixed_rank`, `fixG_law`, `incCnf_spec`, `word_rank`, `wordG_law`, `written_fed`, `epsG_law`, `innerG_law`, `epsC_law`, `innerC_law`, `all_law11`, `limitLaw_of_rest11` | matches |
|   |   | `reader_composite` | needs a hypothesis (C6) |
| 5 | Round 3, 04:42 | `idx_spec`, `all_rank`, `allW_law`, `one_function_law` | needs a hypothesis: sources with a level (C7) |
|   |   | `inner_gen`, `innerW_law`, `all_law13`, `limitLaw_of_rest13` | matches |
| 6 | Two shapes not empty | `jstar_outside`, `kstar_outside` (rank 0: `jstar_target`, `kstar_target`) | matches |
|   |   | `junk_rank` | **overstated** (C8) |
| 7 | Round 4, 13:54 | `third_shape_junk`, `nodel_limit_split`, `omega_children`, `omega_sup`, `mbody_root`, `mstar_times`, `mstar_first`, `mstar_second` | matches; the body's rank 3 is `mbody_rank`, not cited |
| 8 | Closing statement | `allCode13` with `all_law13` | needs a hypothesis: sources with a level (C9) |
| 9 | Names that can be computed, 14:09 | `nameChild_code`, `ltName_code`, `nameFor_sound`, `nameFor_complete`, `comparisonC`, `seed_run`, `move_run`, `moveSeed_run`, `twin_run`, `first_translated`, `missed_translated` | matches |
|   |   | `seed_forced` | needs a hypothesis: root 0; the statement is a lower bound on the length (C10) |
| 10 | Mixed translator, 14:38 | `transMixedR_sound`, `…_total`, `…_agrees`, `executed_order`, `navD_halts`, `navD_decides`, `qiNormalizeC_unique`, `raise_not_root_zero` | matches |
|   |   | `first_exec` … `letter2_exec`, "eight" tapes | **overstated** since round 5: seven theorems remain (C11) |
| 11 | Limit program runs, 15:29 | `sameGR_law`, `allWR_law`, `missed_exec`, `endpointE_iff`, `comparisonE`, `Walk.nameR_sound`, `…_halts`, `…_cmp`, `mixed_pair` | matches |
| 12 | Walk round 4, 16:15 | `pickQ_sound`, `parseE`, `allWP_free`, `allWP_law`, `p_cap2` … `p_raise`, `nameQ`, `across_kinds` | matches |
| 13 | Walk round 5, 17:09 | `kinds_image`, `unK_complete`, `stepS_complete`, `allWS_law` | matches |
|   |   | `parse_complete`, `allWP_class_law` | **overstated**: the class is `AllWB b`, with bounded source codes, not `AllW` (C12) |
| 14 | Digits, 17:30 | `digitsOf_sound`, `digitsOf_halts`, `timesOmegaR_*`, `addR_*`, `backR_*`, `nameOfCut_settles` | matches |
| 15 | Composite translator, 18:15 | `Compose.nameC_sound`, `nameC_halts`, `pTape_place`, `termName_halts`, `Compose.nameR_*` | matches (`nameR` is also the name of the program of entry 11) |
| 16 | Prime limit tapes, 18:56 | `nameJ`, `law_extends`, `translator_of_primes`, `closure_larger`, `Prime.shape` | matches |
|   |   | `sum_parts`, `omega_part`, `parts_induction` | needs a hypothesis: stable, isolated (C13) |
| 17 | Closing rows iterated, 19:25 | `SymBase`, `symD_sound`, `SymBase.found`, `symC_sound`, `symC_settles`, `Desc.unique`, `cmpT_total`, `covered13_extends`, `nameS_total`, `iterated_larger` | matches |
| 18 | General closings, 20:30 | `readG_iff`, `cutOf_spec`, `nameC_total`, `name_total`, `translator_rest`, `cmpV_total` | matches |
|   |   | `Syn.reads`, `parts_of_describable` | needs a hypothesis: values fine at the stage (C14, C15) |
| 19 | Words of different steps, 21:09 | `nameU_total` | matches |
|   |   | `Pass.close`, `MRow.reads`, `small_row`, `nameM_total`, `describable_iff` | needs a hypothesis (C16, C17, C18) |
| 20 | Recursive class, 21:24 | `treeD_iff`, `cmpZ_total`, `nameZ_total` | matches |
|   |   | `every_row` | needs a hypothesis: meaning of "described steps" (C19) |
| 21 | Interior pointers, 21:29 | `Moves.ptr`, `nameY_total` | matches |
| 22 | Interior rows in words, 21:39 | `every_row`, `treeD_iff`, `nameZ_total` | matches (C19 applies) |
| 23 | Tape for every description, 21:43 | `tapeD`, `canonG_iff` | matches (`canonG_settles` gives the budget) |
| 24 | Letters over words, 21:57 | `Pass.over`, class: `every_over` | matches (nonempty letter) |
| 25 | Nested closed row, 22:07 | `Moves.nest`, class: `every_nest` | matches |
| 26 | Any nesting depth, 22:27 | `every_high` | matches |
|   |   | `Moves.high` | needs a hypothesis: d ≥ 2 (C20) |
| 27 | A pointer to any cut, 22:43 | `Moves.cut`, `mk_amount` | matches |
|   |   | `every_cut` | **overstated**: only cuts that a path of the class reaches (C21) |
| 28 | Several rows to one cut, 22:53 | `Moves.rep` | needs a hypothesis (C22) |
| 29 | Words and closings between rows, 23:07 | `Moves.same` | matches; "complete reader" needs a large leaf budget (C23) |
| 30 | Two simplifications, 23:12 | `drop_word`, `drop_cap`, `one_pointer` | matches |
| 31 | Order of rows, 23:13 | `row_lt_iff`, `mix_row` | matches |
| 32 | Any sequence of rows, 23:18 | `Moves.every` | needs a hypothesis on the last row (C24) |
| 33 | Exponent of a list, 23:23 | `Moves.all_rows` | matches |
|   |   | `exN` | **overstated**: "from the row targets alone" (C25) |
| 34 | Ranks with any list of rows, 23:25 | `rows_rank`, `rows_lt_iff` | matches |
| 35 | Lexicographic order, 23:28 | `rowE_lt_iff` | matches |
| 36 | Two cuts of one word, 23:30 | `rowE_order` | needs a hypothesis: earlier rows; exponents, not ranks (C26) |
| 37 | Class without `ptr`, `nst`, `hi`, 23:38 | `plain_row` | matches |
|   |   | `plain_amount` | needs a hypothesis (C27) |
| 38 | Shortest lists, 23:43 | `rows_short`, `canon_short` | matches |

No cited name is missing and no "iff" is claimed where only one direction is proved. The last sentence of the row is out of date (C28).

## (b) Replacement wording

