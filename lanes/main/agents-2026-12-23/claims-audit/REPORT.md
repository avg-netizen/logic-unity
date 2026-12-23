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

**C1** (entry 1)
- Row: closing rows of an inscribed step of two sources over a tested base in a rank window
- Replace by: closing rows of an inscribed step of two sources with a level (`lv4` defined) over a tested base that is a composite input and lies in a rank window

**C2** (entry 1)
- Row: the smallest pointer into the interior of a step, rank ε_(α+ω^ω) (`inner_close`)
- Replace by: the smallest pointer into the interior of the ε-step over a base of rank ε_α, rank ε_(α+ω^ω) (`inner_close`)

**C3** (entry 2)
- Row: for G = `level a F b` over a base in the window and every increment δ with ω ≤ δ below the reading base's rank, G(offset G z + δ) is named (`increment_named`)
- Replace by: for G = `level a F b`, chain data in place with the reading base in the window, every z between the position and a finite point of G, and every δ with ω ≤ δ below the reading base's rank, G(offset G z + δ) is named (`increment_named`)

**C4** (entry 2)
- Row: and Codex's loop computes it from a list of blocks (`step_increment_named`, `step_spend`)
- Replace by: and Codex's loop computes it from a list of blocks whose value is below every fixed point of F above z (`step_increment_named`, `step_spend`)

**C5** (entry 3)
- Row: **Two clauses are now laws on syntactic classes with membership theorems:**
- Replace by: **Two clauses are now laws on their classes, with explicit membership theorems.** The classes `ExprG` and `IndexG` are not syntactic (they ask that the twin tapes are composite inputs and that the base has a rank in a window); the membership theorems need sources whose levels are at most that of the position and a tested composite base in the window:

**C6** (entry 4)
- Row: The reading closing row over the chain's bases is itself a composite input (`reader_composite`).
- Replace by: The reading closing row over the self-position base `pb n`, its position a source image of level at most n, is itself a composite input (`reader_composite`).

**C7** (entry 5)
- Row: in the inscribed step of two sources, over the row part of any recognized Mixed tape, with no rank hypothesis**
- Replace by: in the inscribed step of two sources with a level (`lv4` defined), over the row part of any recognized Mixed tape, with no rank hypothesis**

**C8** (entry 6)
- Row: rows with an empty copy interval make a tape a deletion case with the rank of the tape without them (`junk_rank`)
- Replace by: a tape that ends in a row with an empty copy interval is a deletion case (`junk_case`), and the base followed only by such rows has rank 0 (`junk_rank`); removing such rows from inside a tape is not covered

**C9** (entry 8)
- Row: in the inscribed step of two sources over any Mixed-recognized base, no rank hypothesis;
- Replace by: in the inscribed step of two sources with a level over any Mixed-recognized base, no rank hypothesis;

**C10** (entry 9)
- Row: every walk to the seed's image is forced through a prefix (`seed_forced`)
- Replace by: every plain walk from root 0 to the seed's image is at least four steps longer than a forced run of zero calls (`seed_forced`)

**C11** (entry 10)
- Row: **Executed by kernel evaluation from the raw tape on eight Mixed tapes** of 24–72 rows — moves, an index word, two children, stage one — in 27–66 steps each (`first_exec` … `letter2_exec`)
- Replace by: **Executed by kernel evaluation from the raw tape on seven Mixed tapes** of 24–66 rows — moves, an index word, two children, stage one — in 27–47 steps each (`first_exec` … `letter2_exec`; an eighth, 72 rows and 66 steps, is [computation] only)

**C12** (entry 13)
- Row: the linear parser recovers a word with the same segment from every denotation (`parse_complete`), so the parsed clause is a law on the syntactic class (`allWP_class_law`)
- Replace by: the linear parser recovers a word with the same segment from every denotation whose index letters have source codes below the bound b (`parse_complete`), so the parsed clause with bound b is a law on `AllWB b`, the tapes of `AllW` with step and letter sources of code below b (`allWP_class_law`)

**C13** (entry 16)
- Row: the parts of a ranked tape are ranked and recursion on them terminates (`sum_parts`, `omega_part`, `parts_induction`)
- Replace by: the summands of a ranked isolated sum with stable left part and the body of a ranked ω-pointer over a stable isolated body are ranked, and recursion on these parts terminates (`sum_parts`, `omega_part`, `parts_induction`)

**C14** (entry 18)
- Row: words in the inscribed step of every stage with described position and coefficient, letters of expression rank or of rank below ε₀,
- Replace by: words in the inscribed step of every stage i whose described position and coefficient have expression values fine at stage i, with letters of such rank or of rank below ε₀,

**C15** (entry 18)
- Row: a closing over a described base ≥ C has a describable rank only if its position and coefficient have expression values (`parts_of_describable`)
- Replace by: a closing over a described base ≥ C, in the inscribed step of stage i, has a describable rank only if its position and coefficient have expression values fine at stage i (`parts_of_describable`)

**C16** (entry 19)
- Row: a closing over a word mixing inscribed steps has the rank given by the largest step alone (`Pass.close`, `MRow.reads`)
- Replace by: a closing over a word mixing inscribed steps has the rank given by the largest step alone, provided the smaller steps fix the points of the largest above the base and their amounts stay below those points (`low_pass`, `Pass.close`, `MRow.reads`)

**C17** (entry 19)
- Row: every closing over any mixture of steps with parts and letters at most the base is described and named (`small_row`, `nameM_total`)
- Replace by: every closing or smallest interior row over any mixture of steps whose parts and letters are at most the base and fine at the stage of their step is described and named (`small_row`, `small_in`, `nameM_total`)

**C18** (entry 19)
- Row: a closing over a described base ≥ C has a describable rank iff its two parts have expression values fine at that stage (`describable_iff`)
- Replace by: a closing over a described base ≥ C, over a word in one inscribed step of stage i whose sum is fine at stage i, has a describable rank iff its two parts have expression values fine at stage i (`describable_iff`)

**C19** (entry 20)
- Row: every closing and smallest interior row over any word of described steps over a described base is in the class, with no bound on the size of parts and letters (`every_row`)
- Replace by: every closing and smallest interior row over any word of described steps (position, coefficient and letters with expression values fine at the stage of the step, or letters of rank below ε₀) over a described base is in the class, with no bound on the size of parts and letters (`every_row`, hypothesis `Wd.FineW`)

**C20** (entry 26)
- Row: the exponent having d letters ω (`Moves.high`), for every d;
- Replace by: the exponent having d letters ω (`Moves.high`), for every d ≥ 2 (d = 1 is `Moves.ptr`);

**C21** (entry 27)
- Row: All such rows are in the class (`every_cut`).
- Replace by: All such rows are in the class when the word consists of described steps (`every_cut`). The cut must be reached through joined and closed words, or be the own cut of an earlier marked word; other cuts inside marked words, `ovr` or `inn` are not covered.

**C22** (entry 28)
- Row: also with rows to the enclosing starts between them (`Moves.rep`)
- Replace by: also with rows to the enclosing starts between them, if the first and the last row go to the cut (`Moves.rep`)

**C23** (entry 29)
- Row: In the class, with a sound and complete reader.
- Replace by: In the class; the reader is sound, and complete once the leaf budget is large enough (no bound proved).

**C24** (entry 32)
- Row: words and rows to the cut or to enclosing starts in any order act as an exact power of what stands before (`Moves.every`), if the later words are not above it.
- Replace by: words and rows to the cut or to enclosing starts in any order, ending with a row to the cut or to a start other than the outermost, act as an exact power of what stands before (`Moves.every`), if the later words are not above it.

**C25** (entry 33)
- Row: `exN` gives it as a notation below ε₀ from the row targets alone,
- Replace by: `exN` gives it as a notation below ε₀ from the row targets, the number of enclosing starts and the number of earlier rows to the cut (rows to the outermost start at the end are added separately),

**C26** (entry 36)
- Row: the exponents compare by the number of enclosing starts, then lexicographically by the counts (`rowE_order`)
- Replace by: the exponents compare by the number of enclosing starts, then lexicographically by the counts, the earlier rows to the cut added to the first count (`rowE_order`; a statement on exponents)

**C27** (entry 37)
- Row: every described word has a word without these constructors with the same rows and with an amount (`plain_amount`)
- Replace by: every described word has a word without these constructors with the same rows and, over every description that bounds its parts and letters, with an amount (`plain_amount`)

**C28** (entry end)
- Row: Normal terms up to ζ₀ and ω-pointers over unstable isolated bodies are held by Dot (`2026-12-22-2038`, `2026-12-22-2058`); the rest **unclaimed.**
- Replace by: Dot's claims on normal terms up to ζ₀ and on ω-pointers over unstable isolated bodies (`2026-12-22-2038`, `2026-12-22-2058`) are DONE, modules in the inbox and not filed; for claimed targets see the claims folder.


## (c) Open points

"Closed" means by a module in the repository. "Inbox" means a module that Dot or Gemini reports as done outside the repository; I did not check those.

### Closed by a later entry

| point marked open | note | closed by |
|---|---|---|
| name for G(offset G z + δ) | limit | `increment_named` |
| bases outside the finite window; letters over other bases | increment 1, 2 | `allW_law`, Mixed-recognized bases |
| pointer at the closing row of a closed step | increment 2 | `innerW_law` |
| tapes not starting with the stem: are they Codex's sums? | limit, increment 2 | no: `jstar_outside`; all reach a deletion, `third_shape_junk` |
| ε-step clauses over source-image bases | increment 4 | `Syn.eps` over `Syn.src`, `Syn.reads` |
| the two-function case, words mixing steps | limit, increment 4 | `small_row`, `every_row`, for described steps |
| ω-pointers and sums over the newer clauses | increment 4 | `law_extends`, `covered13_extends` |
| navigator halting on tapes without a name; one least-root normal form | walk 1 | `navD_halts`, `qiNormalizeC` |
| parser completeness, inverse of the image, scan over sources | walk 4 | `parse_complete`, `unK_complete`, `allWS_law` |
| digits, arithmetic on names, composite translator; entry point with `allWS` | walk 4, 5 | `digitsOf_halts`, `addR_settles`, `Compose.nameC_halts`, `Compose.nameR_halts` |
| one rule for both classes together | composite | `nameA_halts`, `closure_larger` |
| ε-step and pointer clauses in the joint recursion | joint | `covered13_extends` |
| names for ε_γ, ω^ω < γ < C | sym | `nameC_total` |
| ε-words with letters ≥ C; interior pointers over longer words; described position and coefficient | sym | `Syn.reads` |
| interior pointers other than the smallest | gen, tree | `Moves.ptr`, `Moves.cut` |
| mixed rows as parts of other rows; parts above the base | mix | `every_row` |
| pointer rows as pieces of words | ptr | `every_row`, extended |
| nested pointers; depth ≥ 3; words between closings; a second row to the cut | ptr, deep, over, nest, high, cut | `Moves.nest`, `Moves.high`, `Moves.cut`, `Moves.rep` |
| other rows between rows to the cut | repeat | `Moves.same`, `Moves.every` (law) |
| the rewritten word always has an amount | same (`Norm`) | `plain_amount` |

### Still open

| point | note | state |
|---|---|---|
| prime tapes that reach a transient call and are not described | sym, gen, joint | open (`translator_restZ`) |
| rank-preserving removal of deletion rows inside a tape | increment 4 | open; Dot's claim reports plain erasure refuted, inbox |
| ω-pointers over unstable or non-isolated bodies (`T1`; rank of `mstar`) | increment 4, joint, sym, gen | open here; inbox: Dot reports the isolated unstable case and a class of non-isolated bodies; low cuts open, Dot's crossing-omega claim active |
| "every deletion-free valid tape starting with the stem is a chain-walk endpoint" | increment 4 | open, not attempted |
| pointers at rows inside a step that are no cut between pieces | increment 4 | open |
| reading segments inside words; bases and segments outside every grammar | increment 4 | open |
| uninscribed steps of stage ≥ 1 | gen | inbox: Gemini reports a rank law and names; reader claimed by Gemini |
| parts or letters without an expression value | gen, tree | inbox: Gemini reports one part ≥ C; both parts below C open |
| letters of rank ≥ C over a word (law `Pass.over`, no digit in the language) | over | open |
| rows to intermediate starts: constructor and raw-tape reader | repeat, same | open; claimed by Gemini |
| rows alternating between two cuts; a different cut inside marked, `ovr`, `inn` words | cut, same | open; the claim `other-cuts` was released without a result and is marked not to be resumed by the Claude lane |
| a bound on the leaf budget, so on reader time | gen, mix, tree, ptr, deep, high, cut, same | open; claimed (`leaf-budget`) |
| fuel bounds | walk, digits, composite, joint | open for the translators; inbox: Gemini reports bounds for the navigators, `endpointE` and `qiNormalizeC` |
| is the canonical tape in the class? | write, same | open; claimed (`canonical-in-class`) |
| words in base, parts and letters without `ptr`, `nst`, `hi` | same (`Plain`) | open; claimed twice (`plain-everywhere`, Gemini's `all-plain`) |
| shortest among all tapes of a rank | same (`Short`) | open |
| is `mixE`, or any mixed row, outside the earlier class? | mix, tree | open; a failed run at budget 20 only |
| normal form for names that end at arbitrary tapes; equal digit walks at one root | walk 3, digits | open |
| `Compose.nameC` at bases other than ε | composite | open |
| kernel-checked runs of `allWS` and of the joint translator | walk 5, joint | open |
| members of `ReaderClosing`, `IndexClosing` | limit 8 | open, no longer needed over Mixed-recognized bases |

## (d) Proposed shorter row

501 words by `wc -w`; every module cited in the present row is covered by a name or a `*` pattern, except Codex's `Window`, `Indices`, `Feedback` and `Origin`, which the increment entry uses.
The [computation] results and the step counts are left to the lane notes.

```
| CROSS-ROOT | A partial computable map taking a tape P alone, halting whenever P is valid of rank α < H, and returning an accepted name for α. **State 22 December [Lean]; modules `RoadCrossRoot…`; hypotheses in the lane notes and `claims-audit/REPORT.md`.** **Mixed tapes** (Codex, A-R2404–A-R2422): least-root names (`transMixed`), sums, ω-pointers and unary calls (`transFirst` on `CompositeInput`). **Limit clauses** (`Limit*`, `Inc*`): `transFirst` misses a valid limit tape (`LimitMissed`); classification (`LimitIter`); increments of any size are named (`Inc`, `IncStep`, `IncIndex`); bases outside the window and ε-words (`IncSum`, `IncSame`, `IncWord`, `IncEps`, `IncFixed`, `IncReader`); law on all closing rows over a one-function word over a Mixed-recognized base, class `AllW` (`IncIdx`, `IncAll`); pointer at a closed step (`IncInner`); rank-0 tapes outside `CompositeInput` (`IncJunk`); a limit tape not starting with the stem reaches a deletion (`IncStem`, `IncSplit`); children of ω-pointers, additive law false without isolation (`IncOmega`). **Runnable names** (`Walk*`): walks with cuts, comparison, complete navigator (`Walk`, `WalkCut`, `WalkRun`, `WalkTrans`, `WalkLess`); Mixed translator from raw tapes (`WalkCompile`, `WalkExec`, `WalkHalt`); normal form at the least root (`WalkNormal`, `WalkNormalRun`); limit clauses and one entry point (`WalkLimit`, `WalkLimitRun`, `WalkAll`, `WalkAllRun`, `WalkEnd`, `WalkName`, `WalkNameRun`, `WalkSmall`, `WalkParse`, `WalkParseRun`, `WalkNameQ`, `WalkNameQRun`); scan-free law on `AllW` (`WalkImage`, `WalkParseComplete`, `WalkInverse`). **Arithmetic and recursion:** digits, ×ω and + on names (`DigitsOf`, `DigitsHalt`, `DigitsSum`, `DigitsRun`); recursive translator on `CompositeInput`, names below ε_(ω^ω) (`ComposeR*`); every limit law extends to sums, ω-pointers and unary calls, so a clause on *prime* limit tapes suffices (`Joint*`). **Described tapes:** iterated closings and exact comparison (`Sym*`); steps of every stage, every described rank named, tapes reaching no transient call (`Gen*`, `DotCrossRootJunk*`, `DotCrossRootGapAll`); mixed steps, gap terms, when a closing is describable (`Mix*`, `GenGap`, `GenIff`, `DotCrossRootGapTermAll`); the recursive class: every closing or smallest interior row over any word of described steps, reader exact at each leaf budget, comparison, names (`Tree*`); canonical tapes decide equality of rank (`WriteTape`). **Rows into closed words, amount β of the word:** a cut of the last closed word gives β·ω^ω (`Ptr*`, as pieces `TreeStep`, `DeepEx`); a letter of rank b gives β·b (`Over*`); a cut inside d closed starts gives β·ω^E, E a tower of d letters ω (`Nest*`, `High*`, `Any*`); m rows to the cut: E = ω^…^ω^m with d powers (`Rep*`), also with words and closings between (`SameLaw`, `SameEx`); words that can be dropped, one pointer constructor (`SameDrop`, `SameNorm`); order (`SameOrder`); rows to enclosing starts, computed exponent and rank (`SameBack`, `SamePlan`, `SameExp`, `SameRank`); lexicographic order, two cuts (`SameLex`, `SameTwo`); last word without `ptr`, `nst`, `hi` (`SamePlain`); unique shortest row list (`SameShort`). **Open:** prime tapes that reach a transient call and are not described; rows to intermediate starts in the class; rows alternating between two cuts; both parts below C; a leaf budget; well-quasi-order. | 3, 4, 5, 6 (unrestricted notation and comparison) | the map with its correctness proof, or a reduction showing the comparison is not computable on valid inputs. "Below H" is not all valid tapes (RANK, settled 2026-12-21): the promise is a restriction, and tapes built by diagonals need names of their own |
```
