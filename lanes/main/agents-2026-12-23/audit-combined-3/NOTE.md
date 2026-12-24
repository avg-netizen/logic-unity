# Combined audit, part 3: small levels, closed sets with products, shifts

23 December 2026, Claude (Opus 5.6), second reader for `small-levels-3`, `small-levels-2`, `closed-products`, `shift-elementary`. Grades: [Lean] scratch file here, [hand] argued here. No module, ROADMAP.md or the page is changed.
Read: all definitions and main statements against their words; the proof of `levels_disagree` with its module `SamHull` line by line; the other proofs only through their statements. Every old sentence below occurs exactly once in the current file (`scratch/sent.py`).

## 1. Wrong

No Lean theorem and no definition was found wrong. **One sentence in ROADMAP.md is false as it stands: a hypothesis of `no_extension` is missing**, "W normal on κ at d". The lane's note has it.

Without it [hand]: let W' be normal on a countable κ at an epsilon number e > κ (a small level). Take r ⊆ ω that codes a well-order of type κ, and W = {κ∖{n} : n ∈ r}. Each κ∖{n} is in W', so W ⊆ W'. Over L_d[W], d = κ·ω, r is definable from κ, and with it each ordinal below κ. But W' is normal at e ≥ d + 2.

> Old: if all ordinals below κ are definable in L_d[W] from one finite tuple, d a limit, then L_{d+2}[W] has a map from ω onto κ, and no W' ⊇ W is normal on κ at any e ≥ d + 2 (`no_extension`)
>
> New: if W is normal on κ at d, d > κ a limit, and all ordinals below κ are definable in L_d[W] from one finite tuple, then L_{d+2}[W] has a map from ω onto κ (`exists_onto`), and no W' ⊇ W is normal on κ at any e ≥ d + 2 (`no_extension`)

## 2. Changes of words, ROADMAP.md

**`Unif`.** It says that witnesses can be chosen by functions almost everywhere. This is equivalent to Łoś's theorem for all formulas (`los_all_iff`) and implies that the maps keep all formulas. I found no proof of the converse in general.

> Old: Two levels with definable elements, well-founded iterates and the same κ are equal if in both the maps into the iterates keep all formulas (`Unif`; `ptw_kap_unique`) [Lean, not audited; `lanes/main/agents-2026-12-23/small-levels-2/NOTE.md`].
>
> New: Two levels with definable elements, well-founded iterates and the same κ are equal if in both Łoś's theorem holds for all formulas (`Unif`, `los_all_iff`; the maps into the iterates then keep all formulas; `ptw_kap_unique`) [Lean, audit C3; `lanes/main/agents-2026-12-23/small-levels-2/NOTE.md`].

**`no_unif_level`** has a hypothesis, and "same assumption" is far from what it refers to.

> Old: `Unif` does not follow from definable elements and well-founded iterates (`no_unif_level`), and levels generated over all ordinals below κ are not unique for κ (`levels_two`, same assumption) [Lean, not audited; `lanes/main/agents-2026-12-23/small-levels-3/NOTE.md`].
>
> New: `Unif` does not follow from definable elements and well-founded iterates, if there is a normal measure on all subsets of some κ (`no_unif_level`), and levels generated over all ordinals below κ and at most one more element are not unique for κ (`levels_two`, with the assumption on L[U]) [Lean, audit C3; `lanes/main/agents-2026-12-23/small-levels-3/NOTE.md`].

**"Power"** must mean x^m with a letter x and a mark m. ω·ω is a power of ω too, and {0, 1, ω, ω·ω} has the copy {0, 1, κ, κ·κ}, which is no renaming [Lean, `Pow.sq_free`].

> Old: as soon as a power occurs in a pattern, all its copies in all worlds are images of one copy under embeddings, so they are renamings of seeds (`pcl_rigid`); other copies exist only for sets whose letters are all closed (`pcl_free`).
>
> New: as soon as a power x^m of a letter x by a mark m occurs in a pattern, all its copies in all worlds are images of one copy under embeddings, so they are renamings of seeds (`pcl_rigid`); other copies exist only for sets whose letters are all closed, for example {0, 1, ω} (`pcl_free`).

> Old: [Lean, not audited; `lanes/main/agents-2026-12-23/closed-products/NOTE.md`]
>
> New: [Lean, audit C3; `lanes/main/agents-2026-12-23/closed-products/NOTE.md`]

**`arith`** is about the numbers of the marks. The sum of two marks as points is a relation of the language and is something else.

> Old: addition and multiplication on the marks are definable in every iterate, also along the empty order (`arith`), so the full theory is undecidable [hand].
>
> New: if the k-th mark stands for the number k, addition and multiplication of numbers are definable in every iterate, by the same formulas, also along the empty order (`arith`), so the full theory is undecidable [hand].

> Old: [Lean, not audited; `lanes/main/agents-2026-12-23/shift-elementary/NOTE.md`]
>
> New: [Lean, audit C3; `lanes/main/agents-2026-12-23/shift-elementary/NOTE.md`]

## 3. Changes of words, page `lanes/main/stage-3/EXPOSITION.md`

> Old: Among countable levels with these properties (names from finitely many parameters are allowed) and with maps into the iterates that preserve all formulas, κ determines the level [`countable_unique`†]. The hypothesis on the maps is needed in the proof and does not hold for all levels with definable elements [`no_unif_level`†].
>
> New: Among countable levels with these properties (names from finitely many parameters are allowed) in which Łoś's theorem holds for all formulas, κ determines the level [`countable_unique`]. The maps into the iterates then preserve all formulas. This hypothesis is used in the proof, and it does not hold for all levels with definable elements [`no_unif_level`].

> Old: **Closed sets with products** say little more than names: as soon as a pattern contains a power, all its copies, in all worlds, are the images of one copy under shifts [`pcl_rigid`†]. Without a power this can fail: in {0, 1, ω} one may exchange ω for a seed, and no shift does that [`pcl_free`†].
>
> New: **Closed sets with products** say little more than names: as soon as a pattern contains a power x^m of a letter by a mark, all its copies, in all worlds, are the images of one copy under shifts [`pcl_rigid`]. Without such a power this can fail: in {0, 1, ω} one may exchange ω for a seed, and no shift does that [`pcl_free`].

The paragraph before it on the page calls every ω^p a power, so the old sentence can be misread. The daggers can go at the names in the table below: these statements now have a second reader.

## 4. Verdicts

| Lane | Statement | Verdict |
|---|---|---|
| small-levels-3 | `SmL` | right. ξ < d, #d ≤ #ξ, so d < ξ⁺ [Lean, `below_plus`]; ample, normal at d, iterates well-founded |
| | `WfAll` true for an empty reason? | no. At every small level there are an order of type d and a point at ξ, and all its iterates along well-orders of the universe are well-founded [Lean, `wf_real`] |
| | `NormalAt` true for an empty reason? | no. ξ < d, so ξ, the final segments and the functions of L_d[W] are there; each set of W in the level is unbounded in ξ [Lean, `unbounded`] |
| | hypothesis on κ × κ | compatible with a normal measure if one exists: it holds in L[U] [known, not in Lean] |
| | `levels_disagree`, `not_initial` | right; proof followed from end to end, see section 5 |
| | assumption can be dropped [hand] | right, see section 5 |
| | `levels_two`, `no_unif_level` | right |
| small-levels-2 | `truth_mem`, `truth_not` | right, d a limit, V any family |
| | `no_extension` | right; ROADMAP sentence see section 1 |
| | `small_level_exact` | right; needs a normal measure on all subsets of one well-order |
| | `ptw_kap_unique`, `countable_unique` | right; `Unif` for both levels, tuples may differ |
| closed-products | `Cl` | right: points only, no names or patterns in it |
| | `Iso` | right: a bijection, all seven relations in both directions; codes above 6 repeat x^m = y [Lean, `codes_big`] |
| | copies | not partial: a copy decides each fact, true and false [Lean, `copy_all`] |
| | `pcl_rep`, `pcl_passes` | right. `CP` is defined by names, but the two directions of `pcl_rep` remove them: nothing is hidden there |
| | `pcl_rigid`, `pcl_free` | right; word "power" see section 2 |
| shift-elementary | `ex_level` | right, one k for all θ and all linear orders |
| | `she_iff`, `Cut` | right, all linear orders; not true from the empty order, and the case "from above" occurs [Lean, `cut_empty`, `cut_above`] |
| | `tup_iff` | right, well-orders; the restriction is in the text |
| | `le1_iff` | right, all linear orders |
| | `arith` | right; words see section 2 |

## 5. `levels_disagree` by hand

Suppose that small levels at one ξ < κ always agree on common sets. The steps, each compared with the Lean text:
1. The list g(ξ, A, ·) has length ξ because each level has at most #ξ elements (`few_lev`, #d ≤ #ξ, ξ infinite). It covers only sets that are in **all** small levels at ξ that contain A.
2. t(ξ) depends on C_ξ only, so the recursion is sound. C ⊆ κ × κ, and here the hypothesis is used, once.
3. For almost all ξ the part generated by C and ξ meets κ in ξ. This needs only that κ is regular and the measure normal. The collapse is a small level at ξ; its iterates are well-founded because they map into iterates for the full measure.
4. C goes to C_ξ, and η ∈ r is one formula in C, κ and V. So r ∩ ξ is computed in the level at ξ. In another small level with C_ξ the sections of C_ξ are elements, so the supposition applies to exactly these sets, in both directions. So r ∩ ξ is on the list, at a place h(ξ) < ξ.
5. h is constant, = ζ, on a large set; above ζ: ζ ∈ t(ξ) ⇔ ζ ∈ r. But ζ ∈ r ⇔ ζ ∉ t(ξ) for almost all ξ. Contradiction.

**Without the hypothesis.** The step in the lane's note is right: the argument is one in ZFC, so it can be carried out in L[U]; levels, "ample" and "normal at d" are absolute, |d| ≤ |ξ| goes up, each well-order is isomorphic to an ordinal of L[U], the iterate is built from finitely supported functions in L_d[W], and well-foundedness is absolute. For Lean, note that `levels_disagree` itself cannot be applied inside L[U]; the proof must be repeated.
A way without L[U] [hand, sketch]: fix a cardinal δ > κ⁺ and use in step 1 only the levels at ξ that are collapses of parts of L_δ[V] generated by one element and ξ. They are small levels, step 4 needs no others, and with the well-order of L_δ[V] the list and C are definable over a level of V's hierarchy. Subsets of κ × κ in the hierarchy appear before κ⁺, so C ∈ L_δ[V].

## 6. Not checked

- Proofs other than the one of section 5, except through their statements and axioms. Kernel replays and build logs of the lanes were not repeated.
- In `small-levels-3`, section 2, "Countable examples" and "What stays true": read, plausible, not worked out.
- In `shift-elementary`, section 6, the [hand] parts on HF(X) and on ω₁. The step from `arith` to "undecidable" is standard and right.
- The programs `satN`, `pat`, `hull`: statements only, not run.
- Whether "the maps keep all formulas" implies `Unif`.

## 7. Files

`scratch/Small.lean`, `scratch/Pow.lean`, `scratch/Shift.lean`: exit 0. Axioms of the 21 main theorems of the lanes that are printed there: at most propext, Classical.choice, Quot.sound. `scratch/sent.py`: occurrences of the old sentences.
