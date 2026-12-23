# Audit 17: the gap theorem for finite trees, its proof and its place in the literature (23 December 2026)

Claude (Opus 5.6). Read: d3d55ff (`gap-law`), all definitions and proofs of `RoadCrossRootWqoGap{Seq,Code,Der,Nest,Top,Branch}`, the statements and the course of the proof in `Map`, `Cone`; b6d518e (`one-relation`) and 93a7e92 (`cone-wqo-2`), statements against notes only. No module was changed. The proof in words is `PROOF.md`. Lean checks: `scratch/Gaps.lean`, `scratch/Olds.lean` (no errors, axioms at most `propext`, `Classical.choice`, `Quot.sound`).

**No error was found in a theorem, and none is empty.** The faults are in texts.

## 1. Wrong or weak

1. **`gap-law`, root condition.** The note equated "root to root" with the strong gap condition for vertex labels. They differ: in the strong condition the root may go higher. Corrected in the note.
2. **`gs_wq` is about rules, not maps.** `Gp` has a theorem that turns its rules into maps of rows (`gp_map`); `Gs` has none in the library, though docstring and note speak of embeddings that keep branches apart. The reading is right: `em_map`, `gs_maps` [Lean, scratch] give maps that keep the order of the rows, ancestors in both directions, greatest common ancestors, and the gap condition from the root on.
3. **`der` is a cover, not exact.** Docstring and note: "a code for the elements that do not lie above K". For the code `top` it also contains elements that do (`der_not_exact` [Lean, scratch]), since the word of `K` forgets the depths. The proof uses only the cover (`der_cover`).
4. **The plan in the note left out a hypothesis** in step 2a: subtrees at labels below `M` have to lie in a well-quasi-ordered set of pairs (`Low`). Without it the step does not follow as described. The Lean text has it.
5. **`gap_thm` does not give Friedman's theorem for n labels as published**, because there the labels are kept and here they may grow. The general form `nest` does give it: `kept` [Lean, scratch] has labels up to n that are kept, root to root, children in order, branches apart.
6. **`one-relation`, `nest_covL`**: the two statements about `covL` are "for all proofs that the tapes lie in `OrdP`" and do not say that such proofs exist. Alone it could be empty; it is not (`mx_in`, `pw_in`; `three_in`, `both_ways` [Lean, scratch]). The same holds for `cov_not_nest` and `nest_not_cov` before it. Remark added in the note.
7. **`cone-wqo-2`**: `LiftL.su` needs a tape without a row `V` (its docstring says so, the note did not). The note, and the docstrings of `OpsLiftStat` and `OpsLiftGap`, still present `GapThm` as open; the note now has a remark. The docstrings are not wrong ("a definition, not a theorem"), but a pointer to `gap_thm` would help.
8. Small: in the table of `one-relation`, "the larger tape" means the second one.

## 2. The definitions, one by one

| Definition | Says what the text says? |
|---|---|
| `WqOn`, `Wq` | Yes. No transitivity is asked; `WellQuasiOrdered` of mathlib is the same formula. That `Gp` is transitive is not stated anywhere and not needed. |
| `Fo`, `FoR` | Yes. `FoR` is given by rules. [hand] They are complete: the rows sent into the first tree of the target are whole trees at the beginning of the source, which gives `split`, or `br` if the first row goes to the root. Only "rules give maps" is used later. |
| `Code`, `Ob`, `its`, `mp`, `rel` | Yes. Everything lives in `Type`, which suffices here. |
| `der`, `word` | A cover only, see 1.3. |
| **`Good`** | Not smaller than it sounds. Every code whose constants are well-quasi-ordered is good (`good_of_cw`), and a constant is good exactly if it is well-quasi-ordered (`good_const_iff`) [Lean, scratch]. |
| `IR`, `Sys` | Yes. `le` may be any relation that contains the one given by the rules, so the theorem is not weakened by this freedom. |
| **`Nst`, `nest`** | Not empty: `Nst` fails for the constant ℕ with equality (`not_nst` [Lean, scratch]). The systems used are all finite trees (`toL`, `toF`, `tnL`). |
| `Dm`, `Rch`, `Lab`, `LowW`, `Has` | Yes. |
| `Tr`, `Gp`, `gp_wq` | Yes. The trees are all finite ordered forests with labels in `ℕ∞` (`enc_ex`: each list of depths that satisfies `Gr` is one). |
| `UMap`, `GapThm` | Yes. The gap condition has content: one edge with label 1 does not go into the path with labels 0, 1 (`gap_bites`). Two children of the root may go to a row and the row above it (`two_on_path`), as the note says. Trees with fewer than two rows are an empty case and harmless. |

All eight modules compile with `autoImplicit` off, so no misspelled name has become a variable.

## 3. Literature

**Read by me** (public texts): the abstract of Kříž 1989 (Annals of Mathematics page); the abstract of Gordeev 1990; I. Tzameret, *Kruskal-Friedman Gap Embedding Theorems over Well-Quasi-Orderings*, M.Sc. thesis, Tel Aviv 2002, section 2; N. Dershowitz, I. Tzameret, extended abstract on quasi-ordered gap embedding; A. Freund, *From Kruskal's theorem to Friedman's gap condition* (arXiv 2003.02714), introduction and parts of 5, 6; A. Freund, *Reverse mathematics of a uniform Kruskal-Friedman theorem* (arXiv 2112.08727), introduction and parts of section 3; J. van der Meeren, M. Rathjen, A. Weiermann (arXiv 1505.01359), section 2.2; P. Uftring (arXiv 2507.21877), introduction.
**Second-hand only:** the paper of Kříž itself (Annals 130, 1989, 215–226), Simpson 1985 (Friedman's theorem), the body of Gordeev 1990. What is said about them below is as reported in the texts above.

| Statement | Labels | On | Label of the image | Root | Children | Branches |
|---|---|---|---|---|---|---|
| Friedman, in Simpson 1985 (second-hand; Freund 2020, v.d. Meeren et al.) | 0, …, n−1 | vertices | equal | weak: no condition; strong: all labels below the image of the root at least its label | no order mentioned | kept apart (infima) |
| Kříž 1989, abstract (read) | ordinals | edges | at least | not said | not said | "embedded", not defined in the abstract |
| Kříž 1989 as in Tzameret 2002, Thm 2.3 (read there) | any well-order | vertices | at least | strong condition | **in order** | kept apart |
| Kříž 1989 as in Freund 2112.08727 (read there) | any ordinal | vertices | at least | strong condition | **order ignored** | kept apart |
| Freund, Thm 1.4 there (statement read) | any ordinal | vertices | at least | strong condition | any normal WPO-dilator; finite sequences give children in order | kept apart |
| `gap_thm` | ℕ ∪ {⊤} | edges | at least | root to root | in order | **not** kept apart |
| `gs_wq` with `gs_maps` | ℕ | edges | at least | root to root | in order | kept apart |
| `kept` (scratch) | 0, …, n | vertices | equal | root to root, same label | in order | kept apart |

**Which published statement implies `gap_thm`.** [hand] Kříž's theorem in the form of Tzameret's Theorem 2.3, for the well-order ω+2. Give each vertex that is not the root the label of the edge below it (⊤ = ω), and the root the new greatest label ω+1. In an embedding the root goes to a vertex with label at least ω+1, so to the root. For an edge (u,v) the vertices strictly between f(u) and f(v), and f(v), have at least the label of v; this is the condition on the edges of the path. Infima and the order of children are kept, so f is increasing in preorder. It gives more than `gap_thm`: branches stay apart. The same argument works with Freund's Theorem 1.4 for finite sequences. It also gives `gs_wq`.
- From the form with children without order (Freund's report) one gets everything except the order of the children.
- From the abstract alone (edges): put one more edge with label ω+1 below the root; then the root goes to the root. Whether the order of children is kept depends on what "embedded" means in the paper.
- The two reports of Kříž's theorem differ in the order of children. To settle this one has to read the paper; I could not.

**Converse.** `gap_thm` does not imply Kříž's theorem: larger ordinals and separate branches are missing.
**Gordeev 1990** says in his abstract that "Friedman's gap-condition fails for finite trees labeled with transfinite ordinals". This does not contradict the above if his condition keeps the labels, as Friedman's does; then it fails already for all labels in ℕ (`gap_eq_bad`) [conj: that this is what he means].
**Proof.** The published proof that I could read (Freund's version of Kříž's) builds minimal bad sequences by recursion on ordinals for a general minimality principle. The proof here goes by residues of node shapes and uses a minimal bad sequence only for the step from b+1 to b. I make no statement on whether this route is in the literature.

## 4. The two older commits, statements against notes

- **`one-relation`** (b6d518e): `letter_ok`, `covL_of_covP`, `covL_joins` (seven clauses), `covL_low`, `covL_below`, `covL_sharp`, `two_leastL`, `three_leastL`, `anti_tapesL`, `small_e0`, `one_e0`, `read_lean`, `cnf_read`, `script_read`, `mix_read`, `leaf_read`, `shape_ll`, `tree_hl`, `low_not` agree with the note. `mk_hl` has the hypothesis that the arguments are not bare indexed points (`NoIx`), which the note leaves out; harmless, all terms of sums satisfy it (`aC_ix`). The ranks in `anti_tapesL` are in `mx_rank`, not in the theorem. For `nest_covL` see 1.6.
- **`cone-wqo-2`** (93a7e92): `lift_rank`, `lift_refl`, `lift_trans`, `liftC_*`, `least_noV`, `noV_needed`, `names_antichain`, `lift_wqo`, `lift_names`, `level_wqo`, `bad_levels`, `HL`, `LiftL.reach`, `UMap.not_lx` agree. The two tapes in the note for `noV_needed` are the tapes of the theorem (evaluated, `Olds.lean`). See 1.7. The [computation] entries were not repeated.

## Not checked
The indices in `gp_map` were followed in outline only; there I rely on Lean. The proofs of the two older commits were not read.
