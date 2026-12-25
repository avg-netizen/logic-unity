# The finite form of covering for canonical codes, and the finite ladder

25 December 2026, Claude Opus 5.6 (subagent, lane E), claim `finite-codes-exact`. Not a blocked row. No safeguard stopped this work.

**Question.** Is the finite form of covering for the canonical codes equivalent over RCA₀ to the finite form for descents in M_ℓ, as the infinite forms are (`covc_iff_ml`)?

**Answer: yes.** `flc_iff_sml`: RCA₀ ⊢ `flcArSent ⟺ smlSent` [Lean], with no hypothesis.

- `flcArSent`: for every k there is n such that among any n canonical codes, the i-th with at most k + i rows, an earlier one is covered by a later one. It is `flmArSent` with "canonical code" in place of "list that is a recognized tape".
- `smlSent`: for every k there is n such that no sequence of n members of M_ℓ descends in which the i-th has at most k + i symbols.

## What is missing

1. No finite form was made for the two rows above the tapes: all terms over c, g, h, k, f (system F), and KT(Σ) (system K⁺). The names for both are finished (`fu_iff_ft`, `kt_iff_kp`), but heights and value bounds for them, and the slowed descents below them, would be new work of the size of finite-tapes-strength and finite-tapes-exact together. Open.
2. No bound for n. In the ∀k ∃w forms w is not n.
3. Bounds other than k + i are not covered.
4. No second reader. No kernel replay.

## What is proved

|t| is the number of nodes of a term (`wt`). The first six lines hold in every model of RCA₀.

| Statement | Theorem | Grade |
|---|---|---|
| hv (L/t) ≤ 16 · (hv L + 1) · (hb t + 1), for a label t in the set L | `FinCod.hv_quo` | Lean |
| hw (W/t) ≤ 40 · (hw W + 1) · \|t\|² | `FinCod.hw_qq`, `hq_LL` | Lean |
| The value of a name W has at most 2^(4 · hw W + 7) symbols | `FinCod.qs_V` | Lean |
| The term behind a canonical code U has at most 2^(4 · rows of U) nodes | `FinCod.wt_tmU` | Lean |
| With `smlSent`: for each k there is n such that among n terms behind canonical codes, the i-th with at most 2^(4(k+i)) nodes, an earlier one is embedded in a later one | `FinCod.good_of_sml` | Lean |
| A term over c, g, h, f with at most m symbols has a code ≤ tc m, an explicit function | `FinCod.le_tc` | Lean |
| **RCA₀ derives `flcArSent ⟺ smlSent`** | `flc_iff_sml` | Lean |
| RCA₀ derives `flmArSent ⟹ flcArSent` and `flcArSent ⟹ fouSent` | `flm_flc_prv`, `flc_fou_prv` | Lean |
| ACA₀ derives `covcSent ⟹ flcArSent` | `covc_flc_aca` | Lean |
| ACA₀ with induction for all formulas does not derive `fouSent ⟹ flcArSent`, nor `foSent ⟹ flcArSent` | `fou_flc`, `fou_flc_inf` | Lean |
| ACA₀ with induction for all formulas does not derive `flcArSent ⟹ flmArSent` | `flc_flm` | Lean |
| The ladder below, also for Peano arithmetic | `ladder`, `ladder_pa` | Lean |
| The finite forms are equivalent over RCA₀ to sentences ∀k ∃w θ, θ bounded | `flc_pi2_prv`, `fou_pi2_prv`, `ftm_pi2_prv`, `pi2_shape` | Lean |

As expected, the heights of `Hts` carry over in idea: label sets are measured by a height, and copying does not raise a height. The label sets of `cover-upper` are other objects, so the functions hv, hw and the bounds were proved again.

**`smlSent ⟹ fouSent` is new.** Before, `fouSent` was derived from `flmArSent` only. A term over c, g, h, f is sent to a term behind canonical codes (`pf`), and embeddings are reflected (`pf_refl`); then `good_of_sml` applies.

## The finite ladder beside the infinite one

From the lowest row to the highest. In each column RCA₀ derives a row from the next higher one.

| Row | Infinite form | Its system | Finite form | From infinite to finite, in ACA₀ | Finite form equivalent over RCA₀ to |
|---|---|---|---|---|---|
| 1. Terms over c, g, f | `gfSent` | canonical codes | `ftmSent` | `gf_nd_prv` with `nd_ftm_aca` | descents of codes, `fndSent` (`ftm_fnd_iff_prv`) |
| 2. Terms over c, g, h, f | `foSent` | M | `fouSent` | `fo_fou_aca` | not known; no finite form for M was made |
| 3. Canonical codes | `covcSent` | M_ℓ | `flcArSent` | `covc_flc_aca` | `smlSent` (`flc_iff_sml`) |
| 4. All recognized tapes | `covSent` | M_Γ | `flmArSent` | `cov_flm_aca` | `smgSent` (`flm_iff_smg`) |
| 5. All terms over c, g, h, k, f | `fuSent` | F | open | | |
| 6. KT(Σ) | `ktSent` | K⁺ | open | | |

What ACA₀ with induction for all formulas does **not** derive:

| Step | infinite ⟹ infinite | finite ⟹ finite | infinite ⟹ finite (the strongest) |
|---|---|---|---|
| 1 to 2 | `Gts.SepFG.full` | `finite_sep` | `gfSent ⟹ fouSent`: `infinite_sep` |
| 2 to 3 | `Gts.SepHG.full` | `fou_flc` | `foSent ⟹ flcArSent`: `fou_flc_inf` |
| 3 to 4 | `Gts.SepKG.full_covc'` | `flc_flm` | `covcSent ⟹ flmArSent`: `sml_flm_inf` |
| 4 to 5 | `Gts.OrdAG.full_cov'` | open | open |
| 5 to 6 | `Gts.OrdBG.full_fu` | open | open |

For Peano arithmetic, which has no variables for sets, the middle column holds too (`ladder_pa`).

**What follows from what.**
- *None of the finite separations follows from the infinite one beside it.* If a system does not derive "infinite 2 ⟹ infinite 3", it could still derive "finite 2 ⟹ finite 3", because finite 3 is a weaker conclusion than infinite 3.
- *The last column gives both others at once.* ACA₀ derives each finite form from its infinite one. So a derivation of "finite 2 ⟹ finite 3", or of "infinite 2 ⟹ infinite 3", would give one of "infinite 2 ⟹ finite 3". The same for the other rows.
- *What is taken over from the infinite proofs:* the theory for each step (transfinite induction along the canonical codes, along M, along M_ℓ), that it derives the lower infinite form, and Gödel's second theorem for it. So it derives the lower finite form at once.
- *What had to be proved for the finite forms:* that RCA₀ derives from the higher finite form that this theory has no contradiction. A descent coming from a contradiction must be slowed down until its sizes stay below k + i (`fou_tc_prv`, `sml_tc_prv`, `smg_tc_prv`).
- *Steps over more than one row* follow from the ones above: if 1 ⟹ 3 were derivable, so would be 1 ⟹ 2.

## The form of the sentences

Exactly: `flcArSent`, `fouSent`, `ftmSent`, as they are written out in Lean, have the shape "∀k ∃n ∀s …" with a quantifier over all sequences s, and with further quantifiers over numbers in the parts. So as written they are not ∀∃ sentences. RCA₀ derives that each is equivalent to a sentence ∀k ∃w θ(k, w), θ with bounded quantifiers only and without variables for sets (`Bdd`). So they are Π⁰₂ up to equivalence in RCA₀. `smlSent` too, through `flc_iff_sml` (`sml_pi2_prv`); `flmArSent` was done before (`flm_pi2_prv`). `smgSent` follows by `flm_iff_smg` (not written as a theorem). The number w bounds n together with a witness for the computations.

The point is a bound for s: a canonical code with at most N rows has a code ≤ cap N, a term with at most m symbols a code ≤ tc m, both explicit functions in RCA₀; so s can be taken below an explicit bound.

## A text in plain words

Three statements about numbers only, each true:

1. *Terms.* For every k there is n such that among any n terms over c, g, h, f, the i-th with at most k + i symbols, an earlier one is embedded in a later one.
2. *Canonical tapes.* For every k there is n such that among any n canonical tapes, the i-th with at most k + i rows, an earlier one is covered by a later one.
3. *All tapes.* The same for all recognized tapes.

Each says that a list which grows slowly cannot avoid a good pair for ever, and that the length at which it must fail depends only on k. For one fixed k and n the claim can be checked by going through finitely many lists. What needs strong axioms is "for every k there is such an n". The third implies the second and the second the first, by proofs in a weak system. In the other direction ACA₀ does not help, even with induction for all formulas: assuming the first, it does not derive the second; assuming the second, it does not derive the third. It does not even help to assume the theorem on infinite sequences one row lower. So the three claims, which look alike, differ in strength in the same way as the theorems on infinite sequences from which they come. The reason each time is Gödel's second theorem.

## Checks

- Program check of the bounds before the proofs: `scratch/codesz.py`, log `scratch/codesz.log`: the bounds for quotients of label sets and of names and for the values, 0 wrong; the controls ("the height grows by at most hb t + 1", "by at most |t|", "a value has at most 40 h or 200 h symbols") are wrong many times. `wt_tmU` and `le_tc` had no program check.
- Official build on the main machine, `RoadWeakBaseFinCodPi2` with all imports: "Build completed successfully (7438 jobs)", exit 0. Axioms of the theorems in the table: at most propext, Classical.choice, Quot.sound.

## Modules

`lean/LogicUnity/CrossRepo/RoadWeakBaseFinCod*.lean`: `Sen` (the sentence), `Low` (to `smlSent`), `Ht`, `Lab`, `Quo` (heights), `Up` (from `smlSent`), `Main` (equivalence, separations, ladder), `Pi2` (the form ∀k ∃w θ).

Texts for the pages: `texts.py` (`--show`, `--apply`). Two of them correct a sentence that is out of date: "from terms to tapes: open" in ROADMAP.md and in the exposition; `tape_sep` settled it (N:finite-tapes-h).
