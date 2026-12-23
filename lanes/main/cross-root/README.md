# CROSS-ROOT: which module answers which question

For readers who have not followed the work. Start with `lean/LogicUnity/CrossRepo/RoadCrossRootMain.lean`: it imports the modules listed here together and
restates 40 of their theorems, each with all its hypotheses and a sentence in plain words. Its proofs only apply the theorems named in them. This page says where the proofs are. What was proved
when, and what each result does not cover, is in `LOG.md` (long); the open questions are in the CROSS-ROOT row of `ROADMAP.md`.

**The question.** A tape is a list of rows, and a valid tape can have an ordinal as its rank. Wanted is a program that takes the tape alone and returns a
name of its rank. This is solved for the classes below, not for all valid ranked tapes.

**To ask about a single tape:** `lanes/main/agents-2026-12-23/tape-tool/tape.sh`, with a `README.md` there. It prints class, rank or name, shortest tape of the class, and the
comparison of two tapes; every printed answer has a theorem (`answer_means` in `RoadCrossRootTool`). The front end is `RoadCrossRootToolMain`.

Module names are short: `LeafRun` is `lean/LogicUnity/CrossRepo/RoadCrossRootLeafRun.lean`. Names in brackets are from `RoadCrossRootMain`.
"Existence" means that the theorem gives no program.

## The recursive class

A tape `stem ++ U` is in the class if `U` is the list of rows of a tree with a description. Trees, steps and words are defined in `TreeSyn`.

| Question | Module | In Main |
|---|---|---|
| Is a tape in the class, and what is its rank? | `LeafRun` (program `descT`; the budget is computed in `LeafTree`) | `class_decided`, `class_rank` |
| Which of two tapes of the class has the larger rank? | `LeafRun` (`cmpT`) | `class_compared` |
| Is there one canonical tape for each rank of the class? | `UniqTotal` (`canonF`) | `canonical_total`, `canonical_sound`, `canonical_unique` |
| How short can a tape of a given rank be? | `UniqForm` (`canonS`), `UniqSrc` (`canonS_shortest`): shortest among all tapes of the class with its rank; tapes outside the class are not covered. | `shortest_total`, `shortest_sound`, `shortest_in_class` |
| Are there shorter tapes outside the class? | `UniqHalf` (`half_nat`, `seed_shorter`): yes, for some ranks. `UniqNear` (`family_least`): not inside the cones of the chains, for ranks `ω^(val t)` with `val t < ε_(ω^ω)`. | |
| Is there a quicker program for `descT`? | `FastRead` (`readD`, `readD_eq`), with a bound on its calls, not on its time (`readD_calls`); the comparison with it is `cmpFast` in `FastUse` | `reader_same`, `reader_calls` |
| Can the class be tested on the normal form? | `WqoClass` (`cl_iff`, `class_iff`; `clQ` with a budget is right when it says yes, `clQ_tree`), examples in `WqoClassEx` | |
| Which ranks and descriptions occur in the class? | `UniqImage` (`class_ranks`, `attained_iff`) | |
| When does the simpler writer `tapeD` stay in the class? | `UniqStay`; an example where `canonG` leaves it: `UniqOut` | |
| Does every infinite sequence of tapes contain a tape covered by a later one? | `WqoTape` (`cov`); for trees `WqoKruskal`, `WqoMono` | `class_wqo`, `cover_rank` |
| Is there a finer order on tapes that also looks at the normal form? | `WqoFine` (`covF`), examples in `WqoNormalEx` | `finer_wqo`, `finer_order` |
| How much of the embedding of trees can a relation on tapes keep? | `WqoForce`, examples in `WqoTapeEx` | |
| When do two words have the same rows? | `WqoRead`, canonical form in `WqoCanon`, examples in `WqoReadEx` | `words_unique` |
| When do two trees have the same rows? What can be read off the rows alone? | `WqoForm`; the computed normal form `nfT` in `WqoNormal` | `trees_unique`, `normal_form_rows`, `trees_share_form` |
| Which markers and amounts can the words of a tape have? | `WqoAns` (`marker_forced`, `amount_rows`, `Co.amount_iff`) | `markers_forced`, `amount_unique` |
| Which constructors of words are needed? | `PureMin` (existence) | `constructors_needed` |
| Which trees can be written without `ptr`, `nst`, `hi`? | `PureIff`, `PureNot` (existence); `hi` is needed with every number: `PureAll` | |

## The joint class

`OrdZ` (defined in `TreeOrd`) is the closure of the recursive class, the assembled blocks (`Assembled U x`) and the valid clear tapes (`Clear`) under sums of a
stable left part and an isolated right part, ω-pointers over non-empty stable isolated bodies, and unary calls backwards to valid tapes.
`OrdK` (`LeafJoin`) is larger.

| Question | Module | In Main |
|---|---|---|
| Is a valid ranked tape in `OrdZ`? Which of two has the larger rank? | `LeafSame`; the halting search is in `LeafAsk`, `LeafHalt` | `ordZ_search_ends`, `ordZ_search_yes`, `ordZ_search_no`, `ordZ_compared` |
| How long are the chains of calls? | `LeafChain`, an example in `LeafLong` | |
| The same questions for `OrdK`, and a name of the rank | `LeafJoin` | `ordZ_in_ordK`, `ordK_search_ends`, `ordK_search_right`, `ordK_named`, `ordK_compared` |
| What lies in `JointInput WideZ` but not in `OrdZ`? | `LeafOut`, `LeafIn`, `LeafRest` | |

The decisions are searches that halt; there is no bound for their running time.

## Names at other bases

A base `T` is supported if `Jumps T F` holds for some function `F`. The programs take a budget. They are right whenever they answer, and on their class the
answer is the same at all large budgets; no such budget is computed.

| Question | Module | In Main |
|---|---|---|
| Names for assembled blocks, sums and ω-pointers | `BasesBlock`, `BasesName` (`nameB`) | `nameB_right`, `nameB_answers` |
| Also blocks `U ++ S (slot U)` with a new step `S` | `BasesNext`, `BasesStep`, `BasesExt` (`nameN`) | `nameN_right`, `nameN_answers` |
| Also products and powers of named blocks | `BasesTimes` (`nameP`) | `nameP_right`, `nameP_answers`, `nameP_compared` |
| A name of ω^x from a name of x | `BasesPower` (`expR`); tables of epsilon numbers in `BasesTable` | `omega_power_named` |
| Does every composite input have a name at every supported base? | `BasesShift` (existence) | `composite_has_name` |
| Runs in the kernel | `BasesRun`, `BasesZeta`, `BasesPowerRun` | |

## Names that changed on 23 December 2026

Two modules declared the same name in several cases, so they could not be imported together. Only names changed, no statement or proof.

| Old | New | Declared in |
|---|---|---|
| `Ends` | `EndTape` | `PureTape` (`Ends` in `LeafAsk` is unchanged) |
| `St`, `Single` | `OpenRow`, `OneOpen` | `PureRows` |
| `node_mem` | `node_has` | `PureHole` |
| `inc_san` | `inc_san_all` | `PureWord` |
| `Same` | `SameAll` | `PureTree` |
| `Kept` | `CoreOr` | `PureRed` |
| `Ext` | `AnsExt` | `LeafAsk` |
| `lowT` | `lowTm` | `LeafJoin` |
| `Tri` | `Ans3` | `LeafCls` |
| `LowR` | `ScrLow` | `UniqMix` (`LowR` in `WqoMark` is unchanged) |
| `cmpR`, `cmpR_eq` | `cmpFast`, `cmpFast_eq` | `FastUse` (`cmpR` in `LeafJoin` is unchanged) |

Older notes, and the copies of the sources in the `scratch` folders, still use the old names.
