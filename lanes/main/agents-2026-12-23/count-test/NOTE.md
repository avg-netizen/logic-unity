# count-test: the core of R₂⁺ has order type |Π¹₂-CA₀|

Lane D, 25 and 26 December 2026, Claude Opus 5.6. M is a model of `theory 0` of the outside project, with all true arithmetic (`Tru M`, `Th0 M` of `../count-lean/NOTE.md`, section 6). [sandbox] means: compiled in the sandbox on the T14, only the axioms propext, Classical.choice, Quot.sound, no sorry. Plan and names R1 to R7: `../count-short/NOTE.md`, section 5. Rows 33 and 35 to 39 were not touched.

## 0. Result

1. **The test has succeeded [sandbox].** "An insertion keeps the laws" is proved in ℕ from `RoadFree.ins_laws`, carried over with `transfer`, and holds in M for each structure given by sets (`ins_M`, `DnS.ins`).
2. **R1 to R7 are done [sandbox], the chain of models included** (sections 3 to 5). No hypothesis is left:

   > `ck_wf`: let M be a model of Π¹₂-CA₀ (`theory 2`) with true arithmetic, k a number and P a set of M. Then there is a family of sets of M that contains P, is a model of ACA₀, and in which each free extension of the empty structure by the pattern C_k is well-ordered.

3. **P4 is done [sandbox]** (`list_wf`): the sums over a well-order are well-ordered.
4. **The count is done [sandbox]:**

   > `core_two_pto : HasType (Core 2 true, <) (pto 2)`: the core of R₂⁺ (the union of the isominimal sets) has order type |Π¹₂-CA₀|. `core_two_three_rows` adds that the standard matrices of three rows have the same order type.

   No hypothesis is left; axioms propext, Classical.choice, Quot.sound. `pto n` is the definition of the outside project: the supremum of the order types of the recursive linear orders that `theory n` (Π¹ₙ comprehension, set induction) proves to be well-founded.
5. The last step (section 6) is that the stages of the program `CoreTwo.prog k` are a run (`run_n`), a statement about finite structures in ℕ.
6. **C's reduction is right in detail,** with one change in the wording (section 2). After the first insertion there was a cheaper way than the one planned: to prove the statements directly in M.

## 1. The coding (R1)

*Points are numbers. The order is a part of the structure.*

| Object | Coding | Name |
|---|---|---|
| structure | five relations: points E, order lt, relation 1 between a point and a list, relation 2, good points G | `Sr` |
| sum | a list of points that does not increase, a number; lists are compared at the first difference | `PT`, `LL`, `LE` |
| task or template V | a number with six entries: d; the list of the new points, in their order; the lists of the pairs for relation 1, relation 2, relation 2 from parameters; the points marked for d | `cp i`, `nw`, `ql`, `p1`, `p2`, `px`, `mu` |
| insertion | new points are free numbers, named in V itself; the old structure stays as it is | `Ins` |
| allowed | `Clo` and `Fit` of the library | `Ok` |

All definitions are made once for a type with the operations `Ops`; ℕ and the numbers of M are the two cases. So the statement in ℕ and the statement in M are literally the same text, and `trG` carries it over.

The coding has been used for everything below without a change, so it can stay for the whole. It has no finite maps as numbers: maps are functions given by sets (`Dt₁ f`), and `mp f l` is the image of a list.

## 2. Is the reduction right in detail?

- **(L) and (M) hold, and are in Lean** for one insertion. `cut N b` is the part of N on the numbers x with ⟨x⟩ < b, with the lists < b; it is a number (`cut_code`). A task allowed over N is allowed over each large part (`ok_cut`). The insertions over the parts tend to the insertion over N (`ins_lim`).
- **The change:** a part does not satisfy betweenness for all lists, only for those in the part. The laws have to be stated in a weaker form for parts (`LwF`), and betweenness comes back after the insertion.
- **The limit is one principle** (`Lim.laws`): a law that holds in all large parts holds in the whole.
- **Inclusion in place of embeddings works** (`InvM`, section 3), also for free numbers (`new_ex`).
- **`Run(D, Q, t⃗)` is not needed as a computable function.** The insertion is again given by sets, so it can be repeated in M; no computability proof is needed after `Pattern`.

*What was harder than thought:* not the use of the sentence inside M (transfer rules about 200 lines, limit about 250), which was C's main doubt, but the bridge in ℕ between coded objects and `RoadFree.ins_laws` (about 500 lines): linear orders from relations, lists over a sum type, `Fin n`. A first version that unfolded everything before the transfer did not end within 110 s; with one rule for each definition the file takes 12 s.

## 3. R2, done directly in M [sandbox]

`ListsM` has the calculus: comparison of lists is an order, total where the points are; images of lists under increasing and injective maps. Each small fact on numbers comes from ℕ by `trG` in one or two lines. After that:

| Statement | Name | In the library |
|---|---|---|
| a covering extends over an insertion if a copy is given | `ins_cov_M`, `copy_cov` | `ins_cov`, `act_val` |
| after a task the new points are a copy of the template | `ins_rea_M`, `ins_copy`, `full_copy` | `ins_rea`, `ins_mark`, `rea_of_tmpl` |
| the task that copies a finite set G over parameters F with targets U exists, and is allowed under the conditions `Dat` | `task_ex`, `task_ok` | `tmpl`, `tmpl_clo` |
| these conditions hold for each rule | `dat_d1`, `dat_d2`, `dat_up` | `move_ok` |
| **each rule gives its copy:** relation 1 downwards, relation 2 downwards with marks, upwards | `rule_d1`, `rule_d2`, `rule_up`, `rule_u` | one step of `free_ref1`, `free_ref2_new`, `free_up` |
| old points keep their relations; points of an earlier stage | `old_R1`, `old_R2`, `new_R1`, `new_R2`, `HisM.ins` | `ins_r1_old`, `ins_his` |
| a new good point on top keeps the laws | `top_M` | `top_laws` |
| V above all of N: laws and invariant | `st_inv` | `st0_laws`, `st0_inv` |
| an insertion below a new point keeps the invariant | `InvM.ins` | `ins_inv` |
| a template over N below c may be put below b, if c ⊏₂ b | `ok_move` | rule v of `move_ok` |
| relation 2 reflects along compositions | `ref2_trans_M` | `ref2_trans` |
| a finite set of points can be listed in its order; free numbers | `srt`, `new_ex` | – |

Two simplifications against the library:

- *The start is an insertion.* V above N is the insertion of V below a new top d, after which d is taken away. So its laws follow from `ins_M` and `top_M`, and the proof of `st0_laws` is not repeated.
- *Rules u and v are one rule* (`rule_up`): a copy may be put below b if its relations 2 from the parameters hold for b, too.

## 4. R3 to R7, without the chain [sandbox]

| Step of C | What is proved in M | Files |
|---|---|---|
| R3: the free extension as a set | stages by recursion on the numbers of M, all given by sets at once; two runs of the same task are isomorphic; a run exists if free numbers are left | `GenM`, `StageM`, `RunM`, `FreeM`, `UnionM` |
| R4: the free extension reflects | relation 1, relation 2 below a new point, upwards | `FreeReflM`, `UpM`, `MoveM` |
| R5: realization, legal tasks | the free extension maps into each structure that realizes the task (`UnivM`, `RealM`); `LegM` | `UnivM`, `RealM`, `LegalM` |
| R6: the class of models | induction along lists over a well-order (`list_ind`); the form of `Ref1` with numbers (`ref1_iff`); certificates; Lemma 3 (`good_ref`); a model is extended by a legal task (`ModM.extend`) | `CertM`, `GoodM`, `ExtM` |
| R7: union, new top, steps | union of a chain (`lim_mod`); complete templates (`TkD.leg`, `cof_tk`); a new top (`ntop_mod`); from the chain to the hypotheses of the new top (`ChM.cert`, `ChM.star`); k steps (`ck_wf_M`, from the hypothesis `Steps M k`) | `LimM`, `TmplM`, `CofM`, `NewTopM`, `PointM`, `StepM`, `CountM` |

Three points of the construction differ from the library and from C's plan:

- **No ordinals and no collapse.** The free extension over N is itself the larger structure, on the same numbers.
- **Room for names is a condition.** A model leaves infinitely many numbers free (`Fre`). A run may be told to avoid a reserve (`Room`), so that the free numbers do not run out in the union.
- **The certificates of a model are three sets** (`CtW`). For each good point v, each l and each task V₀ they give the bound α_v(l) and a witness that V₀ is illegal: a run with a descending set, or a run with a point that does not reflect. The first version had "there is a certificate for each v", with "V₀ is illegal" as a Σ¹₁ clause below number quantifiers. That theorem was also correct. But "there is a model N' with …" was then not visibly Σ¹₂ without a choice principle, and (R) could not have been applied to it. With sets as witnesses, "N is a model" is arithmetical in N and the sets, together with one Π¹₁ clause (well-order), so "there is a model N' with …" is Σ¹₂. The conversion of this sentence into a formula is now in Lean (section 5). For it the enumeration of a run had to become a part of the witness, too.

## 5. The chain of models [sandbox]

| | What | Files | Lines |
|---|---|---|---|
| names | a model that answers a question may use numbers that are needed later. An involution of the numbers moves its new points out of a finite set; models, runs and witnesses go along with it | `RenM`, `RenR`, `RenT`, `AvoidM` | 778 |
| formulas | `Un`: a relation is given by one formula for all models at once; the tactic `un` proves this by the form of the definition. So the class of models and the questions of a step are Σ¹₂ with one formula, and two models that agree on Σ¹₂ (`Chains.Same 2`) give the same answers (`ask_same`) | `UnifM` to `AskM` | 1,365 |
| chain | A ⊂ A′ ⊂ U on the same numbers, A coded in A′, A and U agree on Σ¹₂. The next stage is the least number of an answer in A; the whole chain is a set of A′ (`Cod.seq`); it is a chain in the sense of U (`chm_ex`) | `ChainM`, `StepsM` | 329 |
| k steps | with `BetaModels.chains` for n = 2 and k + 2 models: `steps_chain`, `ck_wf` | `ClosedM` | 116 |

The definition of `fv` in `UnivM` was changed for this: it takes the least index, not a chosen one, since a chosen one has no formula.

## 6. The way to the count [sandbox], and what is left

- **`count_run`** (`OnNat`): if W and e are functions on ℕ with arithmetical graphs, and W is a run for C_k in ℕ with the enumeration e, then "W is a run" is a true arithmetical sentence and holds in every M. So the order of the sums over its union has the minimum property needed in `CountT`.
- **`count_emb`, `core_two_of_emb`** (`EmbM`): another form. It is enough to have, in each model of ACA₀, an increasing map from the coded order into the sums over any run.
- **`count_map`, `core_two_of_run`** (`CodeN`): the coded order `Rk` of the library is mapped into the sums over the program. Proved: the tasks `Wc k n` are computable, `Wc k 0` is C_k with k names, and the map is increasing (`mapSL`).
- **`run_n`** (`RunN`): the stages of the program `CoreTwo.prog k`, written as tasks (`Wc k n`), are a run in the sense of `UnionM`, with an arithmetical enumeration of the data. With `core_two_of_run` this gives `core_two_pto`.

How `run_n` is proved:

| | What | Name, file |
|---|---|---|
| (a) | the stage given by the task `Wc k n` is the structure of the program, relation 1 included, and satisfies `StaM` | `sD_eq`, `sta_tsk`, `gd_prog` (`DictN`, `GenN`) |
| (b) | `Data.put` is the insertion `Ins` with the task of the copy | `qd_of`, `put_eq` (`PutN`) |
| (c) | an instruction that can be carried out has data allowed by `Mv`; allowed data stay allowed; allowed data come from an instruction | `mv_iff`, `mv_of_can`, `mv_mono` (`StpN`), `can_of_mv`, `stp_of` (`RunN`) |
| (d) | the enumeration `eN`: at stage n the data `pt n`, if they fit the step there; otherwise the least data that fit. It is arithmetical, and each data return | `eN_arf`, `fair_n` (`RunN`) |

In (d) lay the point that needed care: an instruction of the program names its witness b, but the data of `Mv` do not. If data t are allowed at some stage after m, then an instruction for t is taken with its witness, and a later stage where both this instruction and t are due. If t are never allowed after m, a stage with an instruction that is never carried out serves. Data with other codes for the same lists (repeated or useless entries) are covered by `Mt`, which asks only for the entries that the copy uses.

## 7. Lines and judgement

| | Estimate | Lines now | State |
|---|---|---|---|
| test (R1, insertion, transfer, limit) | 500 (C) | 1,418 | done |
| P3 (`Truth`, `Finite` in count-lean) | – | 831 | done |
| P6 = R1 to R7 with the chain | about 4,300 with P3 (C) | 10,809 | done |
| P4, P5, P7 | 250 + 700 + 150 (count-lean) | 1,611 | done |

**C's reduction is right.** Corrections in detail:

1. Parts satisfy the laws only in the weak form `LwF` (section 2).
2. `Run` need not be a computable function inside M. The stages are numbers, and the recursion in M gives the run.
3. Which tasks are allowed is decided over N, not over the finite part.
4. The transfer from ℕ pays at `ins_laws` and for small facts on numbers and lists. From there the direct proofs are shorter.
5. The saving against real ordinals is in the ideas, not in the lines: about two lines here for one line of `RoadFreeExt*` (5,116).

*Harder than thought:* the bridge in ℕ to `RoadFree.ins_laws`; the room for names; the certificates as sets; one formula for all models. *Easier:* reflection, where the proofs of the library went over with the same steps; the recursion of the chain; the way back to ℕ, since "W is a run" is itself a true arithmetical sentence. The dictionary between the program and the runs (`DictN` to `RunN`, 1,019 lines) was guessed at 600.

## 8. Weak points

- [sandbox] only: the 53 files are not a part of our library. At the end all of them were compiled again in order, without error.
- Kernel replay (`leanchecker`, without `--fresh`, so each file against its compiled imports) only for the last 11 files, ChainM to RunN: EXIT 0. The other 42 files were replayed in the same way by the main thread afterwards, in six groups: EXIT 0 for each (26 December, 01:12). The whole with `--fresh` was not replayed.
- The results use the outside project (`pto`, `theory`, `pto_eq_rowLimit`) and `BetaModels`. They can not be moved into our library as they are.

## 9. Files and checks

- `outside/`: 53 files, in this order: Pattern, PatternM, InsM, ListsM, CopyM, RulesM, StartM, ReflM, GenM, StageM, RunM, FreeM, UnionM, FreeReflM, UpM, MoveM, UnivM, RealM, LegalM, CertM, GoodM, ExtM, LimM, TmplM, CofM, NewTopM, PointM, StepM, CountM, RenM, RenR, RenT, AvoidM, UnifM, UnifS, UnifR, UnifC, SigM, CodeM, AgreeM, SatM, AskM, ChainM, StepsM, ClosedM, OnNat, EmbM, CodeN, DictN, GenN, PutN, StpN, RunN; 12,420 lines. They need `Truth`, `Finite`, `CountGoal` of `../count-lean/outside/`, `BetaModels` of `../count-beta/outside/`, `RowCores` of `../row-limit-sandbox/outside/`, and modules of outside projects, which are only in the sandbox on the T14.
- **Kernel replay of the five files of the last rounds** (CountGoal, ModelChains, Truth, Finite, BetaModels) with `leanchecker --fresh` on the T14: finished without error (EXIT 0, 48 min).
