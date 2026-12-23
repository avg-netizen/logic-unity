# CROSS-ROOT: third audit of claims against the Lean statements

23 December 2026, Claude (Opus 5.6), subagent. Claim `2026-12-23-0250-claude-opus56-claims-audit-3`. Reading and checking only, no new mathematics. No other note and no Lean module
was edited. Audited, each in its committed version: `42f3a53`, `343b5a2`, `e94f350` (tape-normal), `8445da0` (shortest-tape), `f7229bb` (long-literals), `d5bdfe7` (fast-reader),
`ac07cf8` (marker-choice), `eede9dd` (one-import, Main), `61623da` (tape-tool); LOG.md and `cross-root/README.md` as of `ac07cf8`.
During the audit `187459a` renamed `LowR` to `ScrLow` (UniqMix) and `cmpR`, `cmpR_eq` to `cmpFast`, `cmpFast_eq` (FastUse); names only. The compiled files are those after it.

## Result

- **78 claims** (a claim is one statement of a text with its theorem or theorems): **67 match, 11 are wrong or unclear** (section a). Four are wrong (A1 to A4), seven docstrings leave
  out hypotheses (A5), six are unclear (A6 to A11). No cited theorem is missing, and none of the entries touches a main result of the LOG paragraphs.
- **7 sentences are overtaken** (section b).
- **The three strongest claims are not true for a trivial reason** (section c).
- **The tape tool:** no printed answer about a tape lacks a theorem. Writing ordinals as text is not proved; I compared it with the definitions by hand (section d).
- **`eede9dd` changed names only** in the 13 files (section e).
- **Axioms:** only `propext`, `Classical.choice`, `Quot.sound` (section f).

## (a) Wrong and unclear claims

`Module:line` is the line in `lean/LogicUnity/CrossRepo/RoadCrossRoot<Module>.lean`.

**A1, wrong** (`ordZ_decided` Main:94, `ordK_decided` Main:105, `decRankedZ` LeafSame:246, `decOrdK` LeafJoin:150)
- Text (lanes/main/cross-root/LOG.md:20, at `ac07cf8`): `RoadCrossRootMain` restates 27 of their theorems with all hypotheses, each by one application of the existing theorem
- Replace by: `RoadCrossRootMain` restates 25 of their theorems with all hypotheses, each by one application of the existing theorem, and has two statements (`ordZ_decided`, `ordK_decided`) that only say that the programs `decRankedZ` and `decOrdK` exist
- Reason: The two have the form `@decide (OrdZ P) inst = true ↔ OrdZ P`. Their proof is the general `decide_eq_true_iff`, which holds for every instance and every proposition, so the theorem says nothing about the program. The content is the type of the definition, `Valid P → Ranked P → Decidable (OrdZ P)`. The header of Main ("every proof is one application of the theorem named in it") and `cross-root/README.md` ("restates the 27 main theorems") have the same fault. A statement with content for `OrdZ`: `Valid P → Ranked P → ∃ N, ∀ k ≥ N, (askF k P).isSome`, with `askF_ordL` and `askF_in` for the two answers; `Tool.wide_halts`, `wide_no`, `wide_yes` have this form.

**A2, wrong** (`answer_means` Tool:315, `look_invalid` Tool:132)
- Text (tape-tool/Tape.lean:4, at `61623da`):

```
Reading of the input, printing, and the clock are here; every
answer comes from `Tool.answer` (`answer_means`).
```

- Replace by: Reading of the input, printing, and the clock are here. `valid: yes` and `valid: no` are printed from `patternSyntax` directly (`valid_iff_syntax`); every other answer comes from `Tool.answer` (`answer_means`).
- Reason: `one` calls `OmegaLinedSeeds.patternSyntax P` before the first request. The printed text is backed, but not by `answer_means`.

**A3, wrong** (`answer_means` Tool:315)
- Text (tape-tool/README.md:10, at `61623da`): Exit codes: 0 answered, 1 not valid or not readable, 2 outside both classes, 3 not decided.
- Replace by: Exit codes: 0 the rank or the comparison was printed (with `--cover` a covering question can still be undecided), 1 a tape is not valid or not readable, 2 a tape is outside both classes (for two tapes the other one may be undecided), 3 not decided.
- Reason: In `two` the loop over the covering questions prints `not decided within the limit` and then returns 0. The pairs (`.no`, `.late`) and (`.late`, `.no`) return 2. By reading; not run. The same sentence is in `usage`.

**A4, wrong** (`readD_eq` FastRead:474)
- Text (fast-reader/NOTE.md:17, at `d5bdfe7`):

```
`descT`'s reader took 11, 21, 55, 196 ms on 6, 7, 8, 9 rows of the closing over one stage-0 step, a factor of
about 3.5 for each row;
```

- Replace by: `descT`'s reader took 11, 21, 55, 196 ms on 6, 7, 8, 9 rows of the closing over one stage-0 step, factors of 1.9, 2.6 and 3.6 from row to row;
- Reason: Arithmetic on the numbers of the same sentence: only the last factor is about 3.5; the mean factor is 2.6. The LOG does not repeat it.

**A5, needs hypotheses** (`nameB_answers` Main:129, `nameN_right` Main:134, `nameN_answers` Main:139, `nameP_right` Main:144, `nameP_answers` Main:149, `nameP_compared` Main:154, `omega_power_named` Main:160)
- Text (lean/LogicUnity/CrossRepo/RoadCrossRootMain.lean:117, at `eede9dd`): /-! ## 3. Names at supported bases -/
- Replace by:

```
/-! ## 3. Names at supported bases

In every statement of this section `T` is a supported base (`Jumps T F`). Where they occur, `Ss` is a list of supported bases (`Supported Ss`), `Rs` a list of rules with supported bases and sound tables (`RulesOk T Rs`), and `A` a table of blocks of epsilon rank whose advances lie in the cone of `T` (`AtomsOk T A`). -/
```

- Reason: Seven docstrings leave out hypotheses that only a neighbour names: `nameB_answers`, `nameN_right`, `nameN_answers`, `nameP_right`, `nameP_answers`, `nameP_compared`, `omega_power_named`. For `nameP_compared` add also that both names are at the same `T` with the same `Ss`. The formal statements are complete; one heading repairs all seven. LOG and README say "with all hypotheses", which is true of the statements.

**A6, unclear** (`OrdZ` TreeOrd:139, `OrdL` LeafAsk:343)
- Text (lean/LogicUnity/CrossRepo/RoadCrossRootMain.lean:18, at `eede9dd`):

```
2. **The joint class** `OrdZ`: the closure of the recursive class, the assembled blocks and the clear tapes under sums, ω-pointers and
   unary calls backwards.
```

- Replace by: 2. **The joint class** `OrdZ`: the closure of the recursive class, the assembled blocks (`Assembled U x`) and the valid clear tapes (`Clear`) under sums of a stable left part and an isolated right part, ω-pointers over non-empty stable isolated bodies, and unary calls backwards to valid tapes.
- Reason: The constructors `add`, `times`, `back` have the hypotheses `Stable`, `Isolated`, `0 < D.length`, `Valid P`. `cross-root/README.md` has the same short form.

**A7, unclear** (`amount_iff` WqoAns:49, `Good` WqoStep:179, `Ok` WqoCore:59)
- Text (lanes/main/cross-root/LOG.md:26, at `ac07cf8`): For a good canonical word at a slot above 4, over the description of some tape,
- Replace by: For a canonical word `C` with `C.Ok j` at a slot `j` above 4, over the description of some tape,
- Reason: "Good" is used in two senses. `Co.Good` of the paragraph of 01:50 is `Ok` and `Code` (every step has a code); `amount_iff` needs `Ok` only. The sentence is true, but weaker than the theorem if "good" is read as `Co.Good`.

**A8, unclear** (`askF_mono` LeafAsk:312, `wide_halts` Tool:206)
- Text (tape-tool/Tape.lean:136, at `61623da`):

```
A finished answer is the same at
every depth (`askF_mono`)
```

- Replace by: A finished answer stays the same at every larger depth (`askF_mono`)
- Reason: `askF_mono` has `j ≤ k`; at a smaller depth there may be no answer.

**A9, unclear** (`wide_no` Tool:201, `wide_yes` Tool:196, `ordL_iff` LeafSame:234)
- Text (tape-tool/README.md:29, at `61623da`): | `larger class: no` | `¬ OrdL P`, hence `¬ OrdZ P` | `wide_no` | `askF_ordL`, `OrdZ.toL` |
- Replace by: | `larger class: no` | `¬ OrdL P`, the same as `¬ OrdZ P` (`ordL_iff`): the tape is not in the joint class | `wide_no` | `askF_ordL`, `OrdZ.toL` |
- Reason: The README never says what the larger class is, and "hence" suggests that `OrdL` is larger than `OrdZ`. They are equal (`LeafSame`).

**A10, unclear** (`cov` WqoTape:45)
- Text (tape-tool/Tape.lean:202, at `61623da`): "defined for two tapes of the recursive class only"
- Replace by: "answered for two tapes of the recursive class only (outside it `cov` is false)"
- Reason: `cov` is a total function to `Bool` with value `false` if one tape is outside the class. The tool just does not ask.

**A11, unclear** (`sum_is` ComposeRCompare:27, `sum_between` ComposeRCompare:30)
- Text (tape-tool/README.md:51, at `61623da`): So `C < C + ε₀²`, checked in Lean (`sum_between`), is not found here:
- Replace by: So the comparison of `C` with `sum`, checked in Lean on the names of the two tapes (`sum_is`, `sum_between`), is not found here:
- Reason: The two theorems are about names computed by `nameC`. No theorem in that module says that the rank of `sumTape` is C + ε₀²; this is read off its construction [hand]. The last column of `tests/cases.txt` has the same short form.

## (b) Sentences overtaken by later commits

Each was right for its date.

| # | place | sentence | state now |
|---|---|---|---|
| S1 | LOG 01:49 | Open: that all literal leaves and cuts are long (`LongLits`, [conj]; checked by computation up to 5 rows and on samples); with it `canonS` is shortest on the whole class (`canonS_all`). | Proved in the paragraph of 02:09 (`longLits`, `canonS_shortest`). |
| S2 | NOTE of shortest-tape | - `LongLits` is not proved: [conj]. | Proved since `f7229bb`. |
| S3 | cross-root/README, recursive class | shortest among the trees with long leaves; for the whole class open | Replace by: `UniqForm` (`canonS`), `UniqSrc` (`canonS_shortest`): shortest among all tapes of the class with its rank; tapes outside the class are not covered. |
| S4 | LOG 01:54 | The modules `Wqo*`, `Uniq*`, `Pure*`, `Leaf*` and `Bases*` can now be imported together | Not true from `f7229bb` to `187459a`: `UniqMix` declared `LowR`, as `WqoMark` does. True again since `187459a` (`LowR` in UniqMix is now `ScrLow`). I imported the 41 modules in scope, with Main and Tool, in one file. |
| S5 | LOG 01:54; README says nothing | Not imported: modules not committed at that time (`Tool`, `Fast*`). | Both are committed. Main and the README also lack the later Uniq modules (`canonS_shortest`), the amounts and class test (`Co.amount_iff`, `cl_iff`) and `readD`. |
| S6 | LOG 02:35, NOTE of fast-reader | (`cmpR_eq`, `covR_eq`, `canonR_eq`; `pickR` only for the answer "no") | `cmpR`, `cmpR_eq` are `cmpFast`, `cmpFast_eq` since `187459a` (`cmpR` is also in LeafJoin). The README table of changed names lacks these and `LowR`. |
| S7 | LOG 01:50, NOTE of tape-normal | Not covered: markers and amounts, so a tape with a normal form need not have a described tree. | Markers and amounts are in the paragraph of 02:39. That a normal form does not imply a described tree stays true. |

## (c) The three strongest claims, down to the definitions

**`canonS_shortest`** (UniqSrc). `TreeIn P'` is `∃ U, P' = stem ++ U ∧ ∃ s : Tr, s.rows = U ∧ s.desc.isSome` . So `P'` is any tape that has some described tree, not only a canonical one. Its
literal leaves are all blocks that `leafG n` reads at some budget `n` (blocks read by `describe`, and epsilon blocks read by the parser), so the class is wider than the written forms.
`length` is the number of rows, on both sides with the three rows of the stem; the number of entries is not measured.
- Not empty: `canonS P` answers exactly if `TreeIn P` (`canonS_class`), and `Q` is itself in the class with the rank of `P` (`canonS_sound`). So the minimum is attained.
- Not trivial: the class has tapes of one rank with different lengths. `shortest_sat` in `scratch/Sat.lean` gives, from `start_not_least`, `P`, `P'`, `Q` with all hypotheses and
  `Q.length < P'.length` (20 or fewer against 38 rows after the stem).
- Limit: only tapes of the class are compared, as the LOG says.

**`readD_calls`** (FastRead). `callsD U = (runT U).2.tk` and `readD U = (runT U).1`: value and counter come from the same run, so the bound is about the very program of `readD_eq`. `tk` is raised only in
`memo`, by one for each question to one of the five tables, answered from the table or not.
- Counted: questions for a tape (`readM`), a small block (`smM`), a word (`wordM`), a word with a cut (`raM`), a word with rows to a cut (`rtM`).
- Not counted: words refused before the table is asked (first row is not `stub j`); all loops over rows, stages, steps, splittings and letters; the search for steps
  (`candM`, `stepAt`, `stpF`); comparing keys, which are whole lists of rows; the look-up itself (a tree of depth 12, then a list); the literal readers `leafQ`, `smallQ` and `srcG`. The NOTE names
  the loops and `leafQ`, `smallQ`; `srcG` should be added to its list.
- Not trivial: the counter is not constant (`calls_sat`: more than 0 on the empty tape; 186 to 143906 in the logs), and the bound is for every tape. It is very crude: about 4·10^19 at 12 rows,
  where 186 and 194 calls were measured. It says "polynomial", not "small".

**`amount_iff`** (WqoAns). The hypotheses hold together with a nonempty amount: `amount_sat` in `Sat.lean`, with `g = ⟨smT, clT⟩`, the base `sd`, the step `ins1`, slot 5 and a canonical word for `cap ins1 (one ins1)`; both
sides are true there. Both sides can also be false (`step_no_eps`). `ExaR g` fixes both tests as functions: an exact `g` equals `⟨smT, descT⟩` in all values, so the freedom is only in the program.
The amount `[]` (absorbed) is covered by `amount_iff` and excluded in `marker_forced`, as the LOG says ("nonempty").

**`cl_iff`, `class_iff`** (WqoClass). The hypotheses are met by `smT`, `lfT` (`smT_iff`, `lfT_iff`), and again only by functions with these values; so `cl S B` is always `clT`, and `clT` equals `descT` in all values.
- Not circular: `cl` calls `S`, `B`, `srcG`, `rowN` and itself on shorter tapes (`Agree U.length`, `lev_agree`), not `descT`; `descT` occurs in the proof only (`clF_eq`).
- Both answers occur: `finds` for three tapes; tapes outside the class exist (`epsT_outside`, LeafOut:367: not in `OrdZ`, hence not in the class). `rejects` uses `clQ 60` and is no proof of "outside", as the module says.
- What remains hard sits in `B`: `lfT` is a literal test at the budget `rowsFuel`. The LOG says so.

## (d) The tape tool

- Every answer printed after a request is a case of `Reply.Means` (table in section g). `valid` is printed from `patternSyntax` (A2). Texts about time, depth and "not tried" say nothing about the tape and are right for the code.
- "canonical tape" is the one of `canonF`. It is not the shortest one; since `f7229bb` the README should say so and name `canonS` for that.
- **Ordinals as text, compared by hand with the definitions, not proved:** `S_n(p, q, c)` is `Expr.val` of `.move n p q c`, that is `sectionAfter (stage F n) p q (cnfVal F c)` with F a = ε_a. A digit `(some u, e)` is
  ω^(u+e); for e = 0 the tool writes `u`, right since u is an epsilon number (`expr_fixed`). `e_(…)` is `Desc.rank`. A single expression is written without `e_` (`asExpr_some`, `pureD_rank`). Terms follow `Ot.val`.
  `x*3` stands for three equal neighbours. I found no error.
- `forced` is right: `rowSyntax` allows one step for odd length and for 4 entries, two for 6, 8, … entries.
- For two tapes the first line of the output is `first`, not the tape (README: "The first line of the output is the tape as it was read").

## (e) Renamings of `eede9dd`

`scratch/renames.py`: for the 13 changed Lean files the ten renamings, applied word by word to the text before the commit, give the committed text exactly, white space included. The only new module is Main. `Ends` in LeafAsk is
unchanged, as the README says. No old name is left in a renamed module. The table in the README agrees with this.

## (f) Axioms and sources

- `scratch/Axioms3.lean` (written by `names3.py`, run with `checklib.sh` on the official build) imports the 41 modules in scope together, Main and Tool included, and 12 older ones that hold cited definitions. All their 5160 declarations were followed through all constants
  they use (49732 constants): the only axioms reached are `propext`, `Classical.choice`, `Quot.sound`. No module declares an axiom.
- `#print axioms` for 201 names: nothing else either. `Sat.lean`: the same three.
- `sorry`, `native_decide`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern` do not occur in the 41 sources. All `.olean` files are newer than their sources. UniqMix and FastUse are compiled after `187459a`.
- `scratch/cited.py`: every Lean name in back quotes in the later paragraphs of the LOG, the README and the six notes is declared in the committed sources (`coreBound` in its own library; test names and notation left aside).

## (g) Claims that match the Lean statement

| text, commit | claim | statement |
|---|---|---|
| Canonical words, normal form, LOG 01:50 and first paragraph, 42f3a53, 343b5a2, e94f350 | `Co.Rw a b` iff equal canonical forms, for all `a`, `b`; idempotent | `Rw_canon` WqoCanon:125, `canon_canon` WqoCanon:130 |
|  | words with amounts have the same rows at a slot above 4 iff the canonical forms are equal | `reading_canon` WqoCanon:139 |
|  | codes of steps are found exactly (slots above 4) | `stepOf_iff` WqoStep:148 |
|  | the reader of words answers exactly the good canonical words with these rows | `chk_iff` WqoStep:215, `pw_word` WqoParse:394, `pw_iff` WqoParse:404 |
|  | factors of a product; their product is the block | `fac_product` WqoFac:206, `fac_prod` WqoFac:248 |
|  | shortest non-empty bottom; the word over it is not empty (`WordAt` has 0 < m < length) | `peel_some` WqoNormal:112, `peel_none` WqoNormal:138 |
|  | the form along a described tree is `nfT` of its rows | `nf_tape` WqoNormal:771, `nf_iff` WqoNormal:918 |
|  | the rows are read back, for every tape | `nf_rows` WqoNormal:443, `nf_inj` WqoNormal:458 |
|  | at most n^3 rows are handed to the word reader; the calls of one level have fewer rows than the tape | `work_le` WqoNormal:432, `kids_tot` WqoNormal:332 |
|  | `covF` is reflexive exactly on `TreeBase`, transitive, antisymmetric | `covF_refl_iff` WqoFine:164, `covF_trans` WqoFine:166, `covF_antisymm` WqoFine:168 |
|  | `covF` is a well-quasi-order on the class and monotone for ranks | `covF_wqo` WqoFine:174, `covF_rank` WqoFine:170 |
|  | strictly finer than `covT` | `covF_strict` WqoNormalEx:48 |
|  | the embedding of normal forms: a well-quasi-order on all tapes, not monotone for ranks, also not with `rowsLe` | `formLe_wqo` WqoFine:150, `form_not_ranks` WqoNormalEx:63 |
|  | kernel examples; 415 rows for a tape of 74 | `top_three` WqoNormalEx:35, `top_letter` WqoNormalEx:37, `top_leaf` WqoNormalEx:39, `work_three` WqoNormalEx:45 |
| Tape of least length, LOG 01:49, 8445da0 | `cD` is a lower bound for every described tree with long leaves | `Tr.lower` UniqLow:151, `Tr.Long` UniqLower:29 |
|  | `tapeS D` is in the class, says `D`, has `cD D` rows, comes from such a tree and is shortest among them | `tapeS_least` UniqShort:621 |
|  | `canonS` answers exactly on the class | `canonS_class` UniqForm:48 |
|  | it keeps the rank; equal values iff equal ranks; idempotent | `canonS_sound` UniqForm:59, `canonS_iff` UniqForm:66, `canonS_idem` UniqForm:80 |
|  | shortest among tapes of the rank from trees with long leaves | `canonS_least` UniqForm:85 |
|  | 38 rows against 20 | `start_not_least` UniqForm:137 |
|  | 6 against 7 rows, 95 against 117; never longer than `tapeW` | `stub_short` UniqShort:663, `src_short` UniqForm:147, `short_plain` UniqShort:648 |
|  | with `LongLits` shortest on the whole class | `canonS_all` UniqForm:128 |
| Shortest in the whole class, LOG 02:09, f7229bb | `LongLits` without a hypothesis | `longLits` UniqSrc:118, `Tr.long` UniqSrc:124 |
|  | cuts, leaves and sources are not shorter than the cost | `cut_short` UniqExpo:369, `leaf_short` UniqMix:323, `src_len` UniqSrc:114 |
|  | `canonS P = some Q`, `TreeIn P'`, same rank: `Q` has at most as many rows | `canonS_shortest` UniqSrc:127 |
|  | the same for descriptions | `tapeS_shortest` UniqSrc:131 |
|  | the leaf reader reads what the parser without leaves reads on a block with at most as many rows | `pathLeaf_short` UniqWay:77, `cone_len` UniqWay:63, `flat_len` UniqWay:47 |
|  | lean script: same value in every interpretation, at most as many letters | `leanR_eval` UniqLean:248, `leanR_wt` UniqLean:254 |
|  | readings of the parser fit in the rows | `score_short` UniqExpo:110, `expo_fit` UniqExpo:257, `read_fit` UniqExpo:365, `eps_short` UniqExpo:374 |
|  | legal Mixed diagrams: the plain tape of the form is not longer | `mixed_len` UniqMix:307, `describe_short` UniqMix:312 |
|  | admitted sources: rank of the coefficient, form of a move, source from its form | `coef_lt` UniqSrc:27, `form_mv` UniqSrc:84, `sO_form` UniqSrc:103 |
| Reader with a memory, LOG 02:35, d5bdfe7 | `readD U = descT U` for every tape | `readD_eq` FastRead:474 |
|  | at most `9251*(rows+1)^14` calls, on every tape; calls, not time | `readD_calls` FastRead:480, `Mem` FastProg:54 |
|  | the class is decided by `readD` | `readD_class` FastRead:483, `fastTreeBase` FastRead:486 |
|  | `cmpT`, `cov`, `canonF`, `pickTr` carry over (committed names `cmpR`, `cmpR_eq`) | `cmpFast_eq` FastUse:32, `covR_eq` FastUse:38, `canonR_eq` FastUse:47, `pickR_eq` FastUse:54 |
|  | no step of a word with an amount is lost; one level is exact | `Wd.step_at` FastStep:317, `Wd.in_steps` FastPure:192, `bodyV_eq` FastPure:518 |
|  | at most `4*N^3+8*N^4` places for words and `2*N^3` tapes | `keys_card` FastRead:204, `fam_card` FastRead:70 |
| Markers and class test, LOG 02:39, ac07cf8 | the program returns `c` iff some word with these rows has the amount `c` (see A7 for "good") | `amount_iff` WqoAns:49, `amount_isSome` WqoAns:62 |
|  | exact tests exist | `ExaR` WqoAmt:197, `descT_exact` WqoAns:38, `clT_exact` WqoClass:407 |
|  | the marker is the largest step; no amount below a larger step | `marker_forced` WqoAns:77, `cap_marker` WqoAns:96, `no_amount` WqoAns:85 |
|  | the amount depends on the rows only, if both words have one; whether there is one depends on the markers | `amount_rows` WqoAns:70, `marker_wrong` WqoClassEx:31 |
|  | exact tests for literals give an exact test for the class | `cl_iff` WqoClass:381 |
|  | right positive answers give right positive answers | `cl_tree` WqoClass:367, `clQ_tree` WqoClass:409 |
|  | the level for `U` uses the test only on tapes with fewer rows | `lev_agree` WqoClass:325, `cl_nf` WqoClass:386 |
|  | without hypotheses at the computed budgets | `clT_iff` WqoClass:404, `class_iff` WqoClass:416 |
|  | examples | `finds` WqoClassEx:28, `rejects` WqoClassEx:29, `step_no_eps` WqoClassEx:36 |
| `RoadCrossRootMain`, docstrings, eede9dd | decision, meaning, comparison on the recursive class | `class_decided` Main:40, `class_rank` Main:43, `class_compared` Main:46 |
|  | canonical form: where, what, uniqueness | `canonical_total` Main:50, `canonical_sound` Main:53, `canonical_unique` Main:56 |
|  | well-quasi-order; covering and ranks | `class_wqo` Main:61, `cover_rank` Main:64 |
|  | unique reading of words and trees; the rows are read back | `words_unique` Main:68, `trees_unique` Main:73, `normal_form_rows` Main:76 |
|  | needed constructors | `constructors_needed` Main:81 |
|  | comparison on `OrdZ` and `OrdK`; inclusion | `ordZ_compared` Main:98, `ordK_compared` Main:112, `ordZ_in_ordK` Main:102 |
|  | names on `OrdK` | `ordK_named` Main:109 |
|  | `OrdK` is larger, also strictly: `epsT` is in it and not in `OrdZ` | `epsT_in` LeafRest:40, `epsT_outside` LeafOut:367 |
|  | `nameB` is right whenever it answers; a composite input has a name at every supported base | `nameB_right` Main:125, `composite_has_name` Main:164 |
| Tape tool: printed texts, 61623da | `valid: yes / no` | `look_invalid` Tool:132 |
|  | `recursive class: yes`, `rank`, `canonical tape` | `look_base` Tool:157 |
|  | `recursive class: no` | `look_small` Tool:141, `look_outside` Tool:184 |
|  | `rank: … (below e_0)` | `look_small` Tool:141, `note_lt` Tool:104 |
|  | `larger class: yes`, `rank` | `wide_yes` Tool:196 |
|  | `larger class: no` | `wide_no` Tool:201 |
|  | `comparison: less / equal / greater`; the terms passed on are those of `Look.term` and `wide`, so `Found` holds | `order_lt` Tool:245, `order_eq` Tool:250, `order_gt` Tool:258, `Found.ranks` Tool:222 |
|  | `first covered by second: yes / no` | `answer_means` Tool:315, `cov_eq` WqoTape:49 |
|  | `not tried: its search begins with the same reader` | `askR_eq` Tool:74, `leafR_eq` Tool:60 |
|  | on valid ranked tapes the search ends at large depths | `wide_halts` Tool:206 |
|  | equal canonical tapes exactly for equal ranks | `same_canon` Tool:263 |
|  | any reader equal to `descT` can be put in | `askR_eq` Tool:74, `in_iff` Tool:125 |

## (h) Not checked

- Proofs were not read; the compiled modules and the axiom lists stand for them.
- Measurements and searches ([computation]) were not repeated, [hand] and [conj] statements not judged. I compared the numbers with the saved logs where there are any: the twelve tapes of `fast-reader` and the 26 tool cases agree.
  No saved log was found for the run table of `marker-choice`, the `expo` times of `fast-reader` (`FastLeaf.log` is empty) and its times for 24 and 32 rows of `mixT` (`M3.log` has 0.85 and 3.6 s, the NOTE 0.7 and 3.3 s).
- The tool was not run. A3 and the printing of ordinals rest on reading `Tape.lean`.
- `cross-root/README.md`: I checked the rows and sentences that are about the audited commits or that restate Main. The rows for older modules rest on the first two audits.
- Of the notes I read all cited statements, and list those that the LOG repeats or that carry a result.
- The uncommitted work of the other lanes was not read. Nothing was done on the targets of `lanes/main/BLOCKED-OPUS56.md`.
