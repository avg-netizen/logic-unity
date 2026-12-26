# count-test: one insertion inside a model of ACA₀, and what follows for the plan

Lane D, 25 December 2026, Claude Opus 5.6. M is a model of `theory 0` of the outside project, with all true arithmetic (`Tru M`, `Th0 M` of `../count-lean/NOTE.md`, section 6). [sandbox] means: compiled in the sandbox on the T14, only the axioms propext, Classical.choice, Quot.sound, no sorry. Plan and names R1 to R7: `../count-short/NOTE.md`, section 5. Rows 33 and 35 to 39 were not touched.

## 0. Result

1. **The test has succeeded [sandbox].** "An insertion keeps the laws" is proved in ℕ from `RoadFree.ins_laws`, carried over with `transfer`, and gives for each structure N given by sets of M: if N satisfies the laws and the task V is allowed over N, then `Ins N V` satisfies the laws (`ins_M`) and is again given by sets of M (`DnS.ins`).
2. **It took 1,418 lines, not 500.** About 950 of them are the coding and its bridge to the library, and stay.
3. **C's reduction is right in detail,** with one change in the wording (section 2).
4. **For the rest there was a cheaper way than the one planned: prove the statements directly in M.** With a small calculus of lists in M the proofs of the library can be repeated almost line by line, without any bridge.
5. **In this way the whole combinatorial part of P6 is done [sandbox]:** R1 to R6, the union of a chain of models, the new top, and the induction over the k steps (sections 3 and 4). The final theorem:

   > `ck_wf_M`: if `Steps M k`, then every free extension of the empty structure by the pattern C_k (k a number of M, perhaps not standard) is well-ordered in M.

   `Steps M k` is the only hypothesis left. It says that the chain of models needed for each of the k steps exists. This is the only place where β-models of (R) are used.
6. **`Steps` is not proved,** so the count itself, |Π¹₂-CA₀| ≤ o(C_∞), has no complete Lean proof yet. What is missing, with an estimate, is in section 5.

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
| R7: union, new top, steps | union of a chain (`lim_mod`); complete templates (`TkD.leg`, `cof_tk`); a new top (`ntop_mod`); from the chain to the hypotheses of the new top (`ChM.cert`, `ChM.star`); k steps (`ck_wf_M`) | `LimM`, `TmplM`, `CofM`, `NewTopM`, `StepM`, `CountM` |

Three points of the construction differ from the library and from C's plan:

- **No ordinals and no collapse.** The free extension over N is itself the larger structure, on the same numbers.
- **Room for names is a condition.** A model leaves infinitely many numbers free (`Fre`). A run may be told to avoid a reserve (`Room`), so that the free numbers do not run out in the union.
- **The certificates of a model are three sets** (`CtW`). For each good point v, each l and each task V₀ they give the bound α_v(l) and a witness that V₀ is illegal: a run with a descending set, or a run with a point that does not reflect. The first version had "there is a certificate for each v", with "V₀ is illegal" as a Σ¹₁ clause below number quantifiers. That theorem was also correct. But "there is a model N' with …" was then not visibly Σ¹₂ without a choice principle, and (R) could not have been applied to it. With the three sets, "N is a model" is arithmetical in N and the sets, together with one Π¹₁ clause (well-order), so "there is a model N' with …" is Σ¹₂. *The conversion of this sentence into a formula is [hand], not in Lean.*

## 5. Lines, and a new estimate

| | Estimate of C | Lines now | State |
|---|---|---|---|
| test (R1, insertion, transfer, limit) | 500 | 1,418 | done |
| R1 and R2, the test included | 1,300 | 3,274 | done, with parts of R3, R4 and R7 |
| R3 to R7 without the chain | – | 4,719 | done |
| together | about 4,300 for P3 and P6 | **7,993** | `Steps` open; P3 was a separate 1,500 lines or so in count-lean |

For comparison: the library needs 5,116 lines for the same theorem over real ordinals (`RoadFreeExt*`). So work directly in M costs about one and a half lines for one line of the library, the test and its bridge included.

**What remains** (guesses from the rate so far, not counted out):

| | What | Lines |
|---|---|---|
| (a) | the class and the two questions of a step as formulas, uniformly in M and its β-submodels; number forms of `Ref2` and `Up` | 500 or more |
| (b) | a model that answers a question may use numbers that are needed later: rename its new points into a reserve, but not the names of the task | 300 |
| (c) | the chain itself: least answer in the β-model of level i + 1; the set of all stages; from this `Steps M k` from (R) | 300 |
| (d) | the link with the statement of the count: `RowCores`, C_k as the pattern of the library, order types (P4, P5) | 500 |

The greatest risk is (a): it is the only part where syntax is needed, and the layer so far avoids syntax through `Dn`, which hides the formula. (b) and (c) look like the parts that are done.

## 6. Judgement on C's reduction

**It is right, and it carries the whole combinatorial part.** Corrections in detail:

1. Parts satisfy the laws only in the weak form `LwF` (section 2).
2. `Run` need not be a computable function (section 2). The stages and the finite maps are numbers, so "each covering of stage m extends to stage n" is arithmetical, and that is enough for the induction.
3. Which tasks are allowed is decided over N, not over the finite part.
4. After the first insertion the transfer from ℕ is used only for small facts on numbers and lists. The finite reduction pays once, at `ins_laws`; from there the direct proofs are shorter.

*What was harder than thought, after the test:* the room for names; the certificates as sets; the definability of families (each object that is made by recursion must be given by one set for all stages, about 30 lines each time). *What was easier:* everything about reflection. The proofs of the library went over with the same steps.

## 7. Weak points

- `Steps M k` is a hypothesis. That it follows from (R) is [hand], and only an outline: sections (a) to (c) above. In particular (b) has not been worked out in detail.
- `ck_wf_M` speaks of "each" run. That a run exists follows from `run_ex` with free numbers, for the empty structure without condition.
- The 28 files are compiled, with the axioms printed for the main theorems, but there was no kernel replay of them.
- That `CkM` is the pattern C_k of the library is read off from the definitions, not proved (part of (d)).

## 8. Files and checks

- `outside/`: 28 files, in this order: Pattern, PatternM, InsM, ListsM, CopyM, RulesM, StartM, ReflM, GenM, StageM, RunM, FreeM, UnionM, FreeReflM, UpM, MoveM, UnivM, RealM, LegalM, CertM, GoodM, ExtM, LimM, TmplM, CofM, NewTopM, StepM, CountM. They need `Truth` and `Finite` of `../count-lean/outside/` and modules of outside projects, which are only in the sandbox on the T14. No sorry; axioms of the main theorems: propext, Classical.choice, Quot.sound.
- **Kernel replay of the five files of the last rounds** (CountGoal, ModelChains, Truth, Finite, BetaModels) with `leanchecker --fresh` on the T14: finished without error (EXIT 0, 48 min).
