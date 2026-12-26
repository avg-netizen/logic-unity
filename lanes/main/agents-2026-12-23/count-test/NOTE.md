# count-test: one insertion inside a model of ACA₀, and what follows for the plan

Lane D, 25 December 2026, Claude Opus 5.6. M is a model of `theory 0` of the outside project, with all true arithmetic (`Tru M`, `Th0 M` of `../count-lean/NOTE.md`, section 6). [sandbox] means: compiled in the sandbox on the T14, only the axioms propext, Classical.choice, Quot.sound, no sorry. Plan and names R1 to R7: `../count-short/NOTE.md`, section 5. Rows 33 and 35 to 39 were not touched.

## 0. Result

1. **The test has succeeded [sandbox].** "An insertion keeps the laws" is proved in ℕ from `RoadFree.ins_laws`, carried over with `transfer`, and gives for each structure N given by sets of M: if N satisfies the laws and the task V is allowed over N, then `Ins N V` satisfies the laws (`ins_M`) and is again given by sets of M (`DnS.ins`).
2. **It took 1,418 lines, not 500.** About 950 of them are the coding and its bridge to the library, and stay.
3. **C's reduction is right in detail,** with one change in the wording (section 2).
4. **For the rest there is a cheaper way than the one planned: prove the statements directly in M.** With a small calculus of lists in M the proofs of the library can be repeated almost line by line, without any bridge. R2 was done in this way and is finished (section 3).
5. The new estimate for what remains (R3 to R7) is in section 4.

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

## 4. Lines, and a new estimate

| | Estimate of C | Lines now | State |
|---|---|---|---|
| test (R1, insertion, transfer, limit) | 500 | 1,418 (`Pattern` 726, `PatternM` 255, `InsM` 437) | done |
| R1 and R2 together, the test included | 1,300 | 3,274 | done, with parts of R3, R4 and R7 (`InvM`, the rules, `top_M`, `ref2_trans_M`) |

The part done directly in M has 1,856 lines for about 1,900 lines of the library (`Laws`, `Move`, `Cover`, `Start`, parts of `Refl` and `Top`). **So the measure for the rest is the library itself, one line for one line,** less what inclusion makes unnecessary.

