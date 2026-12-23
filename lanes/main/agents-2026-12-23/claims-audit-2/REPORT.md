# CROSS-ROOT: second audit of claims against the Lean statements

23 December 2026, Claude (Opus 5.6), subagent. Claim `2026-12-23-0135-claude-opus56-claims-audit-2`. Reading and checking only, no new mathematics. `ROADMAP.md`, other notes
and Lean modules were not edited. State audited: commit `cb5b239`, the fifteen commits after `0540772` that change CROSS-ROOT.

## Result

- **95 claims** (a claim is one statement of a paragraph with its theorem or theorems): **80 match, 15 are wrong or unclear** (section a). Two are wrong (A1, A3), one cites a theorem
  that does not show it (A2), five leave out a hypothesis (A4 to A8), seven are unclear (A9 to A15). No cited theorem is missing from the source.
- **9 sentences are overtaken** by later paragraphs (section b). No later paragraph contradicts an earlier theorem.
- **Axioms:** only `propext`, `Classical.choice`, `Quot.sound`, for all 73 new modules and for the 24 `Walk*` names the first audit left out (section c).
- **Not in the row:** commit `42f3a53` (`WqoCanon`) has neither a paragraph nor a NOTE; its lane was still at work.

## (a) Wrong and unclear claims

"Row" quotes ROADMAP.md, line 89; "Replace by" is the proposed sentence. `Module:line` is the line in `lean/LogicUnity/CrossRepo/RoadCrossRoot<Module>.lean`.

**A1, wrong** (`only_ranks` WqoForce:141, `cov_not_ranks` WqoTapeEx:68)
- Row: Limit: a transitive relation on tapes that contains `Tr.le` and holds between tapes of equal rank is the order of the ranks at every upper tape whose description is above the seed or a limit (`only_ranks`); so `cov` leaves out some embeddings (`cov_not_trees`).
- Replace by: Limit: a transitive relation on tapes that contains `Tr.le` on described trees and holds between tapes of the class of equal rank holds at every pair of the class with ranks x ≤ y whose upper tape has a description at or above the seed or a limit (`only_ranks`); if it is also monotone for the ranks, it is their order there. `cov` is monotone and is not that order (`cov_not_ranks`), so it leaves out some embeddings (`cov_not_trees`).
- Reason: The theorem gives one direction, x ≤ y → R U V. The relation that always holds satisfies its hypotheses. The lane note states it correctly.

**A2, wrong as cited** (`redundant_ptr` PureEx:79, `Tr.Soft` PureEx:26, `enough_iff` PureMin:544)
- Row: `ptr` alone is always redundant (`redundant_ptr`).
- Replace by: In trees without `nst` and `hi` at any depth `ptr` is redundant (`redundant_ptr`); that `ptr` is never needed, also next to `nst` and `hi`, is the later `enough_iff`.
- Reason: `redundant_ptr` has the hypothesis `t.Soft`. The sentence itself is true, by the 01:15 paragraph.

**A3, wrong** (`validBound` LeafCount:25, `tapeFuel` LeafNav:150, `budget` LeafTree:455)
- Row: Not covered: running time (the bound is exponential, and the exact search did not finish on 12 rows in 60 s, at small budgets too)
- Replace by: Not covered: running time (the bound grows faster than 2^(L²) in the number L of rows; [computation] the exact search did not finish on 12 rows in 60 s, at small budgets too)
- Reason: `validBound L = (L+1)·(2^(L+3)·(L+4))^L`, so the exponent is quadratic in L. The time is a measurement inside a paragraph graded [Lean].

**A4, needs a hypothesis** (`nameB_sound` BasesName:178, `nameB_settles` BasesName:480, `Supported` BasesBlock:24)
- Row: `nameB T Ss` names the rank of a tape over any base with `Jumps T F`, soundly on every tape (`nameB_sound`) and with one and the same answer for all large budgets on the class `CompositeAt T Ss` (`nameB_settles`);
- Replace by: for a base with `Jumps T F` and a list `Ss` of supported bases (`Supported Ss`), `nameB T Ss` names the rank of a tape, soundly on every tape (`nameB_sound`) and with one and the same answer for all large budgets on the class `CompositeAt T Ss` (`nameB_settles`);
- Reason: `Supported Ss` is left out. It is also a hypothesis of `nameLifted_settles` and `nameLowered_settles`.

**A5, needs a hypothesis** (`nameN_sound` BasesExt:97, `nameN_settles` BasesExt:281, `nameN_cmp` BasesExt:103, `RulesOk` BasesStep:30, `CompositeN` BasesExt:254)
- Row: The extended translator `nameN` has the three theorems on the class `CompositeN` (`nameN_sound`, `nameN_settles`, `nameN_cmp`), closed under sums, ω-pointers and unary calls backwards;
- Replace by: For a list `Ss` of supported bases and rules with supported bases and sound tables (`RulesOk T Rs`), the extended translator `nameN` is sound on every tape (`nameN_sound`), settles on the class `CompositeN` (`nameN_settles`), and its names compare as the ranks do (`nameN_cmp`); the class is closed under isolated sums on a stable left part, ω-pointers over stable isolated bodies and unary calls backwards;
- Reason: `Supported Ss` and `RulesOk` are left out; soundness and comparison are not restricted to the class.

**A6, needs a hypothesis** (`cl_gap` BasesTable:289, `atomTab` BasesTable:142, `cl_pos` BasesTable:185, `cl_next` BasesTimes:491, `Opens` BasesTable:24)
- Row: The table given here reaches below C exactly x < ε_(ε₀) (`cl_gap`), and from C on the self-position bases and the values in the bands; other epsilon numbers can be added by hand.
- Replace by: The standard table without added blocks, `atomTab [] S T` for steps S, T that begin with the epsilon step (`Opens`), reaches below C exactly x < ε_(ε₀) (`cl_gap`); from C on it reaches the self-position bases (`cl_pos`) and the next values of the points in the bands (`cl_next`, if S feeds T); other blocks can be added as a list.
- Reason: `cl_gap` is for the empty list only. The table of the kernel runs has two added blocks.

**A7, needs a hypothesis** (`amount_plain` PureWord:213, `amount_not_fine` PureEx:105, `lowA` PureTop:50)
- Row: An amount does not imply `FineW` (`amount_not_fine`), and fineness is not needed (`amount_plain`).
- Replace by: An amount does not imply `FineW` (`amount_not_fine`), and fineness is not needed over a base that bounds the parts and letters (`amount_plain`).
- Reason: `amount_plain` assumes `e.San (lowA D)`.

**A8, needs a hypothesis** (`digitsOf_enough` LeafDigits:336)
- Row: and the digit descent for the rank of a tape `X` needs fuel at most `tapeFuel X.length` (`digitsOf_enough`).
- Replace by: and for a tape `X` reached by a walk from the chain root number i, the digit descent at every root number n > i succeeds with fuel `tapeFuel X.length` (`digitsOf_enough`).
- Reason: The tape is given by a name, and the root of the descent must be above it.

**A9, unclear** (`zetaStep_is` BasesZeta:182, `zetaStep_miss` BasesZeta:176)
- Row: and the kernel names the 10-row tape `stem ++ rootZero ++ T 5` that the previous version did not name (`zetaStep_is`).
- Replace by: and the kernel names the 10-row tape `stem ++ rootZero ++ dBase 5` (`zetaStep_is`); the previous version gave no name for it at budgets up to 40 [computation].
- Reason: No theorem says that `nameB` fails on this tape; `zetaStep_miss` is about `endpointE` at budget 40.

**A10, unclear, partly superseded** (`pair_gap` BasesNext:473, `zeta_gap` BasesZeta:154, `eps_step` BasesExt:360, `products_named` BasesExt:382, `products_settle` BasesTimes:455)
- Row: Not covered: F 0 ≤ x < C (`pair_gap`, `zeta_gap`: these tables never answer there), the parts above C outside the bands, and other products and powers with a new block on the left (`products_named`: names exist, no program).
- Replace by: Not covered by these tables: F 0 ≤ x < C (`pair_gap`, `zeta_gap`) and the parts above C outside the bands. The epsilon step over a block of `Blk Ss` of epsilon rank is named by `nameB` at every supported base (`eps_step`). Other products and powers with a new block on the left have names (`products_named`), and since the 01:40 paragraph a program where both ranks lie in the closure of the table (`products_settle`).
- Reason: The gap belongs to the tables, not to the translator at the epsilon base, and the last clause is out of date.

**A11, unclear** (`derived_step` BasesExt:346)
- Row: At `upgrade T` every assembled block of epsilon rank gets the one value `deriv F 0` (`derived_step`);
- Replace by: At `upgrade T` the step over every nonempty block of `Blk Ss` of epsilon rank has the one value `deriv F 0`, with a settled name (`derived_step`);
- Reason: The value belongs to the tape U ++ T (slot U), not to the block U.

**A12, unclear** (`Tr.Fit` PureTree:56, `redundant_fit` PureNot:396)
- Row: at every open plain row the word is one closed row, or has no `nst`/`hi`, or has all parts and letters at most the base.
- Replace by: at every row `row opn`, at every depth, the word is a single closed word (outermost constructor `cap`, `inn`, `ptr`, `ovr`, `nst`, `hi` or `mk`), or has no `nst`/`hi` outside its parts and letters, or has all parts and letters with expression values at most the base.
- Reason: "One closed row" is `Wd.shut`, which includes pointer rows; `Wd.Soft` does not look into parts and letters; `Bounds` speaks only of parts with an expression value.

**A13, unclear** (`covT_antisymm` WqoTape:235, `covT_wqo` WqoTape:204, `covT_refl_iff` WqoTape:193, `cov_equiv` WqoTape:96)
- Row: it holds in both directions exactly at equal ranks (`cov_equiv`), so it does not separate tapes of equal rank. `covT`, which also asks for the embedding of the lists of rows, is a well-partial-order on the tapes (`covT_antisymm`, `covT_wqo`).
- Replace by: between tapes of the class it holds in both directions exactly at equal ranks (`cov_equiv`), so it does not separate tapes of equal rank. `covT`, which also asks for the embedding of the lists of rows, is a well-partial-order on the tapes of the class (`covT_refl_iff`, `covT_trans`, `covT_antisymm`, `covT_wqo`).
- Reason: The class is named only for the well-quasi-order; both statements need it.

**A14, unclear** (`twin_ptr` WqoReadEx:46, `twin_cat` WqoReadEx:33, `twin_ovov` WqoReadEx:35, `twin_mk` WqoReadEx:49)
- Row: A checked pair for each kind of rewriting is in `WqoReadEx`.
- Replace by: Checked pairs are in `WqoReadEx` for the three rules, for `cap`, `inn`, letters and `ptr`, and for closed rows, open rows and a literal leaf; there is none for `nst` and `hi`.
- Reason: The eleven `twin_` theorems use neither `nst` nor `hi`. `reading` covers both.

**A15, unclear (pointer)** (`opR_sound` BasesPower:432, `cl_all_iff` BasesTable:272, `products_settle` BasesTimes:455)
- Row: `RoadCrossRootBasesPowerRun`]:**
- Replace by: `RoadCrossRootBases{Term,Arith,Power,Table,Times,PowerRun}`]:**
- Reason: The cited theorems are in `BasesPower`, `BasesTable` and `BasesTimes`; only the runs are in the module named.

## (b) Sentences overtaken by later paragraphs

Each was right for its date. The later paragraphs do not refer back to them, except in S4 (the 01:13 paragraph says that the criterion is settled).

| # | paragraph | sentence | state now |
|---|---|---|---|
| S1 | composite translator, 00:41 | blocks `U ++ T (slot U)` of rank above ε_(ω^ω); | settled in part by the 01:14 paragraph: x < F 0 and the bands from C upwards (`own_step`) |
| S2 | leaf budget, 00:46 | and the wider closure `OrdZ`/`cmpZ`, where the recursion depth is still fuel. | settled on valid ranked tapes by a halting search, 01:06 and 01:15 (`decRankedZ`, `cmpZL_spec`); there is still no computed bound |
| S3 | ptr, nst, hi, 00:48 | Not covered: `Fit` is sufficient, not shown necessary; whether `hi` without `nst` is redundant is open. | both answered at 01:15: `Fit` is not necessary for the tree itself (`fit_not_necessary`), and necessary up to the choice of the tree (`pure_iff_fit`); `hi` is not redundant (`hi_not_redundant`) |
| S4 | canonical tape, 00:50 | Open: a computable bound for the budget, and the exact condition under which `canonG` stays inside. | settled at 01:13: `canonF` needs no budget, and `tapeD_in`, `canonG_in` give the condition |
| S5 | tapes of the class, 01:03 | Not shown: a normal form that keeps the words of the tape, | settled in part: `tree_reading`, `tape_form` at 01:32 (existence), and for the forms of words a computed normal form in `WqoCanon` (`Rw_canon`) |
| S6 | joint reader, 01:06 | whether `OrdL` is larger than `OrdZ`. | settled at 01:15: they are equal (`ordL_iff`) |
| S7 | recursive class, 22 December 21:24 | No bound on the leaf budget. | settled at 00:46 (`treeD_budget`) |
| S8 | words and closings between rows, 22 December 23:07 | complete once the leaf budget is large enough (no bound proved). | settled at 00:46 (`treeD_budget`) |
| S9 | class without `ptr`, `nst`, `hi`, 22 December 23:38 | Words inside the base, parts and letters are not rewritten. | settled at 00:48 and 01:15: not possible in general (`not_redundant`); exact list of needed constructors in `enough_iff` |

Also: the NOTE of `unique-reading` says that `Rw` has no normal-form function in Lean; `WqoCanon` has one since 01:33 (`canon`, `Rw_canon`).

Proposed sentence for `42f3a53`: **Canonical form of word forms [Lean; `RoadCrossRootWqoCanon`]:** `Co.canon` is a program, two forms are joined by the three rules iff their canonical
forms are equal (`Rw_canon`), so `Co.Rw` is decidable, and two words with amounts have the same rows at a slot above 4 iff the canonical forms are equal (`reading_canon`).

## (c) Axioms and sources

- `scratch/Audit{Bases,Wqo,Leaf,Uniq,Pure}.lean`, run with `scratch/checklib.sh`: as `tools/check.sh`, but `LogicUnity` is read from the official build. All `.olean` files used for
  the 73 modules are newer than their sources.
- Every declaration of 85 modules (the 73 new ones and `WalkRun`, `WalkExec`, `WalkHalt`, `WalkNormal`, `WalkNormalRun`, `WalkLimitRun`, `WalkNameRun`, `WalkParseRun`, `WalkNameQRun`,
  `WalkAllRun`, `DigitsRun`, `ComposeRRun`) was followed through all constants it uses: 8126 declarations, and the only axioms reached are `propext`, `Classical.choice`,
  `Quot.sound`. No module declares an axiom.
- `#print axioms` for 382 cited names and the 24 names of `claims-audit/scratch/audit-skipped.txt`: 406 lists, 352 with the three axioms, 33 with one or two of them, 21 with none.
- `sorry`, `native_decide`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern` do not occur as words in the `Bases`, `Wqo`, `Leaf`, `Uniq`, `Pure` and `Walk` modules.
- **Name clashes.** These pairs of modules cannot be imported together, since both declare the name: `LeafAsk` and `PureTape` (`Ends`), `LeafAsk` and `WqoForm` (`Ext`), `LeafJoin` and
  `WqoTapeEx` (`lowT`), `PureWord` and `WqoRead` (`inc_san`), `PureRows` and `WqoMark` (`St`), `PureHole` and `WqoMark` (`node_mem`). Each was tried. No published theorem is affected, but a file that
  uses, for example, `cmpL` and `enough_iff` together does not compile. The remedy is a namespace in one of the two; I changed nothing.

## (d) Claims that match the Lean statement

| paragraph, commit | claim | statement |
|---|---|---|
| Composite translator at every supported base, 729af0f | at the epsilon base with the list [`epsStep`] the class is `CompositeInput` | `compositeAt_eps` BasesName:447 |
|  | names over `lifted T j` are the names over T with root at least j | `denotes_lifted` BasesShift:119 |
|  | both classes named at both bases (with `Supported Ss`, see A4) | `nameLifted_settles` BasesShift:180, `nameLowered_settles` BasesShift:190 |
|  | the epsilon base has the least height | `eps_height` BasesShift:65 |
|  | the rank of every `CompositeInput` has a name at every supported base, existence only | `composite_named` BasesShift:103 |
| Structural well-quasi-order on trees, 8d01f29 | `Tr.le`: a tree may go into base, parts and letters, a word only into words | `Tr.le` WqoSyn:111, `Wd.le` WqoSyn:155, `Tr.inW` WqoSyn:132 |
|  | quasi-order | `Tr.le_refl` WqoOrder:163, `Tr.le_trans` WqoOrder:342 |
|  | well-quasi-order on all trees | `Tr.le_wqo` WqoKruskal:734 |
|  | monotone for the ranks of described trees | `Tr.le_rank` WqoMono:581 |
|  | the plain embedding is not monotone, through a position and through a letter | `plain_part` WqoEx:101, `plain_letter` WqoEx:112 |
|  | leaves by `Mixed.Cover` or by the terms of the reader | `tmLe` WqoSyn:44, `oLe` WqoSyn:35 |
|  | `TapeLe` has both properties; decidability and transitivity not shown | `TapeLe` WqoEx:39, `tape_wqo` WqoEx:50, `TapeLe.rank` WqoEx:42 |
| Leaf budget, 0a08310 | `budget U` depends on the number of rows only and is enough | `treeD_budget` LeafTree:464 |
|  | membership in the class is decided by a run without a budget | `treeBase_iff` LeafTree:474, `decTreeBase` LeafRun:263, `descT_iff` LeafRun:231, `treeT_eq` LeafRun:223 |
|  | `cmpT` answers with the order of the ranks on the class, and only there | `cmpT_spec` LeafRun:276, `cmpT_class` LeafRun:288 |
|  | of two tapes in the cone of a root the one of larger rank reaches the other | `linear` LeafNav:62 |
| ptr, nst, hi at every depth, 3451ac5 | the three constructors are not redundant; `holeT` has 139 rows and one `nst` | `not_redundant` PureNot:390, `holeT` PureHole:39, `holeT_desc` PureHole:41 |
|  | it is enough that the last word is free of them | `hole_last_word` PureNot:302 |
|  | redundant on `Fit`, same rows and description (meaning of `Fit`: A12) | `redundant_fit` PureNot:396 |
| Canonical tape and the class, 2fa8130 | `canonG` can leave the class | `canonG_outside` UniqOut:691, `outer_out` UniqOut:680 |
|  | exact set of the descriptions of trees | `attained_iff` UniqImage:504, `Att` UniqTree:56, `HeldS` UniqTree:38 |
|  | ranks of the class | `class_ranks` UniqImage:576 |
|  | two well-formed descriptions without a tree | `succ_out` UniqOut:708, `empty_out` UniqOut:741 |
|  | `canonW` stays in the class with equal rank, for all large budgets | `canonW_sound` UniqImage:533, `canonW_settles` UniqImage:542 |
|  | equal rank iff equal value | `canonW_iff` UniqImage:553 |
|  | idempotent | `canonW_idem` UniqImage:571 |
| Well-quasi-order on tapes, 3aa79b3 | the value of `cov` does not depend on the trees | `cov_trees` WqoTape:61 |
|  | reflexive exactly on the class, transitive, well-quasi-order, monotone | `cov_refl_iff` WqoTape:68, `cov_trans` WqoTape:74, `cov_wqo` WqoTape:82, `cov_rank` WqoTape:88 |
|  | `own` uses a tree chosen by a total program | `own` WqoPick:286, `pickTr_iff` WqoPick:270 |
|  | two trees of one tape can be incomparable, in four ways | `split_cat` WqoTapeEx:41, `split_row` WqoTapeEx:44, `split_leaf` WqoTapeEx:50, `split_cap` WqoTapeEx:52 |
|  | `cov` leaves out some embeddings | `cov_not_trees` WqoTapeEx:73 |
| Joint reader without budgets, 43a4359 | some depth is enough on every valid ranked tape | `askF_halts` LeafAsk:514 |
|  | `cmpL` is total and exact on `OrdL`, which contains `OrdZ` | `cmpL_spec` LeafHalt:116, `OrdZ.toL` LeafAsk:369 |
|  | `OrdL` is decidable on valid ranked tapes | `decRanked` LeafHalt:82 |
|  | a transient call takes L rows to at most 2L(2L+1) | `M_length_le` LeafChain:100, `growL` LeafChain:90 |
|  | rows of the images bounded from the tape and the number of calls | `uch_length` LeafChain:127 |
|  | a tape of `OrdZ` with four rows and a chain of 376 calls (membership: `t4_in`, LeafLong) | `t4_chain` LeafLong:39 |
| Canonical form without a budget, 46c8bcc | answers exactly on the class | `canonF_class` UniqTotal:52 |
|  | value in the class, same rank | `canonF_sound` UniqTotal:63 |
|  | equal values iff equal ranks | `canonF_iff` UniqTotal:75 |
|  | idempotent | `canonF_idem` UniqTotal:89 |
|  | criterion for `tapeD`, with `D.Ok` | `tapeD_in` UniqStay:413, `Fr` UniqStay:84 |
|  | the same for `canonG` on tapes of the class | `canonG_in` UniqStay:431 |
|  | no literal tape inside `tapeD D` has an infinite exponent | `tapeD_lc` UniqLit:259 |
|  | 13 rows against 8 | `seed_short` UniqTotal:116 |
| Blocks U ++ T (slot U), 6f4155c | `nextOf` is constant on the window | `nextOf_window` BasesNext:34 |
|  | `nextR` sound for sound tables, settles exactly on covered names | `nextR_sound` BasesNext:97, `nextR_settles` BasesNext:118, `nextR_covers` BasesNext:132 |
|  | covered: x < F 0 from a name of F 0, and the bands without data | `firstTab` BasesNext:175, `stdTab_band` BasesNext:357 |
|  | absorbed products and powers, products with ω | `BlkN` BasesStep:32 |
| `OrdL` = `OrdZ`, 601eefa | `OrdL P ↔ OrdZ P` for every tape | `ordL_iff` LeafSame:234 |
|  | the exponent reader accepts exactly the assembled blocks; decidable | `expo_iff` LeafSame:176, `decAssembled` LeafSame:191 |
|  | `OrdZ` decidable on valid ranked tapes | `decRankedZ` LeafSame:246 |
|  | total exact comparison on `OrdZ` | `cmpZL_spec` LeafSame:251 |
|  | `OrdZ` lies in `JointInput WideZ` | `OrdZ.joint` LeafSame:330 |
| Which constructors of words are needed, ff780a4 | exact condition for a set of constructors | `enough_iff` PureMin:544, `Enough` PureMin:503 |
|  | same rows, same description, no conditions | `red_tree` PureRed:708 |
|  | `hi` is not redundant without `nst` | `hi_not_redundant` PureMin:574 |
|  | `hi` is needed with every number | `hi_each` PureAll:299, `hi_numbers` PureAll:338 |
|  | pure form iff a described `Fit` tree with the same rows | `pure_iff_fit` PureIff:73 |
|  | `Fit` of the tree itself is not necessary | `fit_not_necessary` PureIff:117 |
| Unique reading, 915a069 | same rows at a slot above 4 iff the three rules join the forms | `reading` WqoRead:397, `Rw` WqoCore:67 |
|  | the form covers all constructors and drops markers and budgets | `Wd.nf` WqoRead:206, `Wd.core` WqoRead:194 |
|  | steps with keys and the same rows | `step_unique` WqoRead:482, `steps_same` WqoForm:311 |
|  | two described trees with the same rows | `tree_reading` WqoForm:614, `Same` WqoForm:458, `Ext` WqoForm:461 |
|  | all described trees of a tape against one of them, existence | `tape_form` WqoForm:618 |
|  | markers decide which words are described | `marker_free` WqoReadEx:52 |
| ω^x, products and powers on names, 2283c27 | `opR` is right whenever it answers | `opR_sound` BasesPower:432, `AtomsOk` BasesPower:215 |
|  | it settles exactly on the closure | `opR_settles` BasesPower:492, `opR_only` BasesPower:437, `expR_iff` BasesPower:506, `Cl` BasesPower:246 |
|  | the closure is everything below the height iff the table has every epsilon number below it | `cl_all_iff` BasesTable:272 |
|  | products and powers of blocks with ranks in the closure; `nameP` as before (hypotheses: A5 and `AtomsOk`) | `products_settle` BasesTimes:455, `nameP_sound` BasesTimes:256, `nameP_settles` BasesTimes:439, `nameP_cmp` BasesTimes:262 |
|  | runs for ζ·ε₀ and ζ^ζ | `zetaMul_is` BasesPowerRun:105, `zetaPow_is` BasesPowerRun:113 |
| `JointInput WideZ` against `OrdZ`, cb5b239 | larger, also at a rank below the height | `joint_not_ordZ` LeafOut:398 |
|  | three clauses with a tape outside | `path_outside` LeafOut:295, `gap_outside` LeafOut:170, `innT_outside` LeafOut:377 |
|  | the clauses that lie inside | `mixed_tree` LeafIn:248, `pure_clear` LeafIn:35, `MixIn.tree` LeafIn:240, `RowOn.gen` LeafIn:265, `covered_split` LeafIn:346 |
|  | `OrdK` is decidable on valid ranked tapes | `decOrdK` LeafJoin:150 |
|  | names and total exact comparison without a hypothesis on ranks | `nameOf_spec` LeafJoin:290, `cmpK_spec` LeafJoin:296 |
|  | what is left is `RestK` | `wideZ_split` LeafJoin:310, `RestK` LeafJoin:306, `joint_split` LeafJoin:326 |
|  | comparison with `RestK` at ranks below the height | `cmpR_spec` LeafJoin:365 |
|  | decision reduced to `RestK`; not empty outside `OrdK` | `decOrdR` LeafJoin:370, `innT_rest` LeafRest:92, `innT_out` LeafRest:82 |
| Canonical form of word forms (commit message only), 42f3a53 | `Rw a b` iff equal canonical forms; `Rw` is decidable; words with amounts have the same rows iff equal canonical forms | `Rw_canon` WqoCanon:125, `reading_canon` WqoCanon:139, `canon_canon` WqoCanon:130 |

## (e) Smaller points

- Numbers checked in the kernel (`scratch/Lens.lean`, exit 0): `selfT 0` 15 rows, `epsT` and `innT` 18, `stem ++ redundant` 13, `stem ++ zetaStep` 10, `T4` 4, `mixT` 46, `letT` 54.
  139 rows of `holeT` and 65 rows of the `canonG` example are in the library (`hole_len`, `outer_scan`).
- NOTE of `transient-chains`: "calls to the empty tape" should read "calls to `base`, the two-row tape of rank 0"; `base` has two rows.
- `redundant_fit`, `red_tree`, `tape_form`, `composite_named`, `products_named` give existence, not a program. The row says so for the last two and claims no program for the others.
- `GapT`, the test in `OrdK`, is not shown equal to `GapAssembly` (the NOTE of `joint-ordz` says so; the row says "all assembled terms", which is right as an inclusion, `gap_in`).
- Some paragraphs carry a time later than their commit (01:06, 01:15, 01:32, 01:36 and 01:40, committed 01:04, 01:14, 01:28, 01:35 and 01:34).

## (f) Not checked

- Proofs were not read; the compiled modules and the axiom lists stand for them. I read the statements, and the definitions where the wording depends on them.
- Measurements, interpreter runs and Python experiments ([computation]) were not repeated. [hand] and [conj] statements were not judged.
- Of the notes I checked the claims that the row repeats, and read the other cited statements without giving each a verdict. Gemini's and Dot's modules in the inbox were not checked; for
  `GeminiCrossRootAllPlain` I only compared its main statement with the one sentence in the row, which it supports.
- The paragraphs of 22 December were checked by the first audit and were read here only for sentences that are out of date.
- `lanes/main/BLOCKED-OPUS56.md` lists targets such as a decision of `RestK` and blocks for the epsilon numbers above C. Only the committed statements about them were read.
