# cover-bases: covering over every base step; the two relations read from the rows on canonical tapes

24 December 2026, Claude (Opus 5.6), subagent. Finite syntax and models of RCA₀; no ranks of tapes, nothing on strength or independence.

**Result.** Both parts are proved in Lean. Covering does not depend on the base step, and neither does the question whether two legal sources have the same rows. Four new modules, 820 lines; no existing module changed.

## Weak or missing

1. **No second reader** for the four modules.
2. The definition of a base step (`Bat.Base`, `IsStp`) is taken as it stands, with all its conditions. Nothing is said about whether they are needed.
3. Covering over S is *defined by sources*: some legal sources p, q have the tapes U, V, and the tree of p embeds in that of q. `cvr_tap` shows that the choice of p, q does not matter. It is not a relation read from the rows over S: `RCov`, `RSCov`, `Rcm.RCv` were not carried to other steps.
4. `rLt S` orders the tapes of all legal sources by value. Different tapes can have the same value, so it is no linear order on them. On canonical tapes it is `tLt S` (`rLt_tp`), which is one.
5. No parser over S: for canonical tapes the source is found by the search below the bound (`Bat.rdS`, `cvr_rdS`). For other tapes over S it is not proved that they form a set of the model, or that covering on them is one.
6. Transitivity of `Cvr S` is not stated; reflexivity is (`cvr_refl`).
7. The derivations in RCA₀ exist by the completeness theorem and are not written down.
8. Part 1 is on ℕ and for the base ε only. That ⊑ and ⊑* differ on canonical tapes is shown by one pair of tapes (62 and 120 rows, of which 49 and 87 are kept by the reading), checked by the kernel; no description of when they agree.

## Part 1: canonical Mixed tapes (`RoadMixedRecogCan`, on ℕ)

`read` and ⊑ (`RCov`): the reader and the relation for canonical tapes. `readS` and ⊑* (`RSCov`): those for all recognized tapes.

* `readS_can`: for each canonical code U, `readS U` without the marks of the links is `read U`. So F* is the old forest.
* `readS_code`: more exactly, all links are marked there, and there is no content item.
* `rcov_of_rscov`: U ⊑* V implies U ⊑ V.
* `rcov_not_rscov`: the converse fails, for the tapes of `kX`, `kY`. There the exponent of the kid goes to the exponent of a kid inside the kid; ⊑ allows this, clause (5) of ⊑* does not.

This does not repair the point that Theorem A for ⊑* uses the well-foundedness of the values (`../rows-recognized-2/NOTE.md`, point 2).

## Part 2: every base step, in every model of RCA₀

`tap S p`: stem and rows of p over S. `Rc S U`: U is the tape of a legal source over S; the canonical tapes `Tp S` are among them (`tp_rc`).

| Module | Name | Statement |
|---|---|---|
| `CvbTree` | `tree_rows` | legal sources with the same rows over S at a level have the same tree `ts` |
| | `rows_change` | legal sources have the same rows over S at a level iff they do over S′ |
| `CvbCov` | `cvr_tap` | the tape of p is covered by that of q iff `ts p` embeds in `ts q` |
| | `cvr_change` | so covering does not depend on the step |
| | `cvr_clash`, `cvr_clash_tp` | if U is covered by V, V is not before U; for `rLt S` and for `tLt S` |
| | `cvr_good`, `cvr_good_tp` | KT(Σ) gives good pairs, for `Rc S` and for `Tp S` |
| | `good_change` | whether there are good pairs over S does not depend on S; KT(Σ) is not used |
| | `cvr_eps` | over ε covering is `Cov`, that of the recognized tapes |
| | `cvr_set` | on the canonical tapes over S covering is a set of the model |

**Does covering depend on the step at all? No.** The tree `ts p` does not mention the step, and by `rows_change` the steps also identify the same sources.

**Proofs.** `tree_rows` and `rows_change` are one induction on p. If p and q are moves, `Bat.move_eq` and `Bat.base_eq` (the lemmas behind `Bat.unique_reading`) give operands with the same rows and words that agree letter by letter (`rows_mov`); then the trees agree (`sA_eq`) and the rows over S′ agree (`wr_congr`). The raises in front of a seed are the case where the rows are F. For `cvr_clash` and `cvr_good` one goes to ε: the parser gives a source with the same rows over ε, the same value and the tree `sh` (`norm`), and there `cover_clash` applies. So the condition on the first row enters only through the lemmas of `Bat`.

**Sentences** (`CvbSen`; X, Y are set variables for steps; `tru_…` says what each means in a model, with S for every step):

| Sentence | Says | Derivable |
|---|---|---|
| `stpTreeSent` | `tree_rows` for every X | `stpTree_prv` |
| `stpRowsSent` | `rows_change` for all X, Y | `stpRows_prv` |
| `stpCvrSent` | `cvr_change` for all X, Y | `stpCvr_prv` |
| `stpClashSent` | `cvr_clash` and `cvr_clash_tp` for every X | `stpClash_prv` |
| `stpGoodSent` | good pairs for the tapes over every X | from KT(Σ): `kt_stpGood_prv`; true in ℕ: `stpGoodSent_nat` |

## Checks

Official build of all four modules: exit 0. Kernel replay (`leanchecker`) of each: exit 0 (`scratch/replay.out`, `scratch/replay-sen.out`). Axioms: propext, Classical.choice, Quot.sound. No `sorry`, no `native_decide`.

## For a second reader

`tap`, `Cvr`, `rLt`, `Rc` in `CvbCov`; `dTwoX`, `Df.goodX` and the five `tru_…` in `CvbSen`; in `RoadMixedRecogCan` only the statements and the pair `kX`, `kY`.
