# The programs of the lane are computable

New modules: `RoadCrossRootMainComp` (the theorems to read), over `RoadCrossRootMainComp{Core,Tac,Lib,Raw,Type,Rec,Tree,More,Hand}` and the generated `RoadCrossRootMainComp{Tab,Syn,Read,Name,Search}`. Namespace `RoadCrossRoot.Comp`. `Computable`, `Partrec`, `ComputablePred` are those of mathlib. Nothing new is named; `MainQuestion`, `NamesC`, `NamesA` are untouched.

## Result

| Programs | Theorem |
|---|---|
| validity, `Raw.case`, copies, copying, completion, rule 5, `rawStep` | `valid_computable`, `case_computable`, `copies_computable`, `copied_computable`, `completion_computable`, `M_computable`, `step_computable` |
| runs | `runP_partrec`; on a ranked tape the value is `runK`: `runP_eq` |
| table, recursive class, comparison there | `tab_computable`, `treeBase_computable`, `compare_computable` |
| `askB lf` for every computable leaf test `lf`; `askF` | `ask_computable`, `rank_term` |
| membership of `OrdK`, `OrdC` on valid tapes with a rank | `ordK_test`, `ordC_test`: one partial recursive function that halts there and never gives a wrong answer |
| `nameCl tabS` | `nameCl_computable` |
| known cases of the main question | `names_named : Names (NamedC tabS)`, `names_ordK : Names OrdK`, `names_right` (no wrong name on any tape) |
| depth of the search | `depth_ends`, `depth_ranked`: if every valid tape has a rank, `DepthByRows` and `DepthByTape` hold |

## Limits

- `Computable`, not `Primrec`. Only `rawStep` was known to be primitive recursive (`BOPath.Primitive.raw`, before this lane). No bound on time or budget.
- `depth_ranked` finds the bound by a search over all valid tapes with `n` rows. It says nothing without the hypothesis, and gives no closed form.
- The types inside the programs (`NONote`, `Tm`, `Te`, `Expr`, `Mixed`, `Tr`, `Sp`, `Wd`, `Desc`, `Ot` and others) have encodings made here, by explicit bijections with ℕ; constructors and case distinctions are proved computable for them. The statements on names, runs and classes mention only tapes, numbers, Booleans and names. `rank_term` speaks of `Ot`.
- Not done: the leaf test of `OrdA` (`Wide.leafA`), hence no `Partrec` test for `OrdA`; the comparisons `cmpC`, `cmpJ`; the fast forms of the programs (tables, `Tool`, `endF`), which are proved equal to the plain ones. The leaf test of `OrdA` needs encodings of the types of `Wide` (`At`, `Te NA` and the tables). No obstacle is known.
- `asmI` has no theorem: its values lie in a type with proofs inside. The translator only asks whether there is a value (`leafCB_eq`).

## Method

`RC F I R e`: `e` is computable relative to an oracle `F`, on inputs with `I`, and on input `c` it asks `F b` only for `R c b`. From this come the recursion theorems `fix`, `fix_meas`, `fix_lex` and the mutual `fix_two`, `fix_three`: a recursive program is computable if its right side is, with calls that are smaller in a measure. The tactic `rc` follows the term; rules are marked `@[rcomp]` (functions), `@[rcomb]` (functions with programs as arguments) and `@[rceq]` (equations: replace a program by an equal one that can be followed).

Programs that needed an equal form or a proof by hand:
- `canO`: a search with `Nat.find` and a proof that it ends. `search_comp`: a search that is known to end is computable.
- `tryAt`: terms over `Fin n`, with `n` an argument. Replaced by terms over ℕ (`tryAt_eq`).
- `scriptToCnf`, `pack`: children given by functions `Fin n → _`; lists instead (`scriptL_eq`, `pack_eq`).
- `Mixed.rows`, `descend`: they pass on a changed tape function; instead they pass on how often it was raised (`rows_eq`, `descend_eq`). `dnP` builds nested functions; a list instead (`dnP_eq`).
- `Wd.fin`: the last insertion first (`lstS`), then its step (`fin_eq`).
- The mutual recursions `Tr.rows`/`Wd.den`/`Wd.mkpos` and `Tr.desc`/`Sp.key`/`Wd.inc`: `fix_three`.

## Also

`Calc.Gen.LastTerm` was declared twice. In `RoadCrossRootWqoFseg` and the modules over it it is now `LastPow`; `Main`, `MainOpen`, `WqoOpen`, `WqoEgap` can be imported together (`scratch/Joint.lean`).

## Repeat

`scratch/drive.sh`, `scratch/drive4.sh` write the harness with the blocks `b4`–`b8`; `auto.sh` runs it: one statement for each definition on which the translator depends, 476 and 32 statements, 0 failures. The harness leaves out `ONote.repr`, `NONote.repr` (ordinals, used in proofs only), constructors with proofs, `asmI`, and `Trial.run` (treated through its argument). `emit.py` writes the modules. The modules do not depend on the harness. Axioms: `scratch/AxComp.lean`.
