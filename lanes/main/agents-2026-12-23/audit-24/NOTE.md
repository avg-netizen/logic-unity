# Audit 24: a normal measure of L_δ[V] in terms of the levels

23 December 2026, Claude (Opus 5.6). Read: commits 37e1eba (`RoadCrossRootMainCoitLit{Tup,Lev,Normal}`) and 9c3978a (`RoadCrossRootMainCoitLit{Uni,Los,Long}`, which came during the work), sections 7 and 9 of `lanes/main/stage-3/EXPOSITION.md`, the docstrings of `RoadCrossRootMainStageThree{Lev,Ex,Calc}`. No module and no page was changed. No theorem is wrong.

## Wrong or misleading

1. **A theorem is announced that does not exist.** The header of `CoitLitNormal` says "`NormalAt.complete`: V is κ-complete for sequences in L_δ[V]". There is no such theorem in the module or elsewhere (`scratch/Ax.lean`). The statement is true: `complete` in `scratch/Ex.lean` proves it [Lean] from `IsMeasure.complete`. The proof can be moved.
2. **`NormalAt` is weak for δ ≤ κ, and its docstring does not say so.** Then no function κ → κ is in L_δ[V], and each set in L_δ[V] is bounded. The sets that contain a final segment of κ satisfy `NormalAt` for every limit κ and every δ ≤ κ, for example for κ = ω (`weak` [Lean]). `normalAt_iff` is not affected: there κ is the place of an element of a well-order of type δ, so κ < δ. The docstring should say "meant for κ < δ". The page says κ < δ.
3. **The club filter is not a counterexample in general.** From one normal measure on all subsets of some Ω there are a regular uncountable θ and an ample E > θ such that the club filter on θ satisfies `NormalAt` at E (`club_normal` [Lean]). In general: this holds for each closed limit of closed ordinals between θ and the length of an iterate along θ of a structure that obeys the rule (`club_measure` [Lean], in terms of `IsMeasure`). Without such an assumption it can fail: if V = L and θ = ω₂, the ordinals below ω₂ of cofinality ω form a set in L_{ω₂+1}, and it and its complement are stationary [hand].

## 1. The definition, field by field

- `sub`, `empty`, `tail`: as usual. `inter`, `ultra`: only for sets in the level, as intended. V may have other elements; nothing is asked of them, and they do not change L_δ[V].
- `normal`: `regr` is {x < κ : f(x) < x}, `fiber` is {x < κ : f(x) = a}. For κ < δ, δ ample, nothing of the usual notion is lost:
  - closed under larger sets in the level: `IsMeasure.mono` [Lean].
  - nonprincipal: {a} misses a final segment [hand].
  - f regressive on a set X in V: `regr` contains X, so it is in V. If f is defined on X only, put f(x) = x elsewhere; this is in the level, since δ is a limit [hand].
  - κ-complete for sequences in the level: `complete` [Lean].
  - κ regular in the level: if f : β → κ is cofinal, β < κ, then the final segments above f(i) are in V and their intersection is empty, against completeness [hand].
  - κ > ω: `Page.omega_lt` [Lean].
  - amenable: {i < κ : the i-th set is in V} is in the level for a sequence in the level, since V is a predicate of the levels and δ is a limit [hand].

## 2. The equivalences

- Both directions of `numF_lev`, `numR_lev`, `numb_lev` have content. From numbers to levels: one more definable step above a closed ordinal (`dt_dl`). From levels to numbers: `number`, which needs room below δ.
- `V ⊆ P(κ)` is needed: `low κ V` forgets the other elements of V, L_δ[V] does not. Example: V = {κ + n : n ∈ B} with B ⊆ ω not in L. Then B is in L_δ[V], but it has no number over `low κ V` [hand]. In `normalAt_iff` this is on both sides.
- `Ample` is used for the direction from levels to numbers, and in the proofs for the other direction as well, to find closed ordinals. Whether a closed limit of closed ordinals is enough is not known.
- `Ample` holds in the cases on the page: each uncountable cardinal, and cofinally many ordinals below a regular uncountable cardinal, also countable ones [`ample_card`, `exists_ample`].
- κ < δ enters where it must: κ is the bound for the tuples in `tuples` for sets and relations. For functions the bound is the maximum of κ and a bound of the values.
- Tuples: one entry is the entry itself, two are the ordered pair of `ZFSet`, three are ((a, b), c), by `rfl` (`scratch/Ax.lean`). A function κⁿ → δ is the set of its (n+1)-tuples. For n = 0 this is the set of its one value.

## 3. Examples and counterexamples (`scratch/Ex.lean`, EXIT 0, usual axioms) [Lean]

- `normalAt_ofZ`: a normal measure on all subsets of κ satisfies `NormalAt` for every δ.
- `club_normal`: the club filter, see above.
- `not_principal`: the sets that contain a fixed a < κ never do; `tail` fails.
- `not_omega`: for κ ≤ ω and ample δ > κ no V does, so no ultrafilter on ω does.

## 4. The page

- Section 7: the two sentences are right as they stand. "(`CoitLit*` is newer than audit 23.)" can become "audit 24". The club filter on θ can be named as a second example, once `club_normal` is in a module.
- Section 9, item 1: right. Item 2: right. It can now be sharper: for ample δ the functions κⁿ → δ are those in L_δ[U]. So for finitely many steps the ordinals should be those of the usual iterated ultrapower [hand]; the steps, the limits, and the elements that are not ordinals are not proved.
- **Item 3 is out of date since 9c3978a**, see section 6. Replacement: "**Which level an iterate is.** For ample δ the length E of the iterate is ample [`iter_ample`], and the sets of the iterate are exactly the sets of ordinals that are bounded in E and belong to L_E over the club filter [`iter_sets`]. That the iterate, with its elements that are not ordinals, is this level is not proved." Item 4 can then be joined to it.

## 5. The docstrings of `StageThreeLev`, `StageThreeEx`, `StageThreeCalc`

They say what the theorems say, with these small points:

- `omega_lt`: "κ > ω, if κ ≠ 0; and κ ≠ 0 since ..." should be "κ > ω". There is no such hypothesis.
- `iter_long`: speaks of J; the statement has the ordinal E and takes `E.ToType` for J.
- `common_occurs`: does not say that both iterates are taken along a third cardinal κ. Here, and for `Limits` and `limits_large`, "limit" includes the least element.

## 6. Commit 9c3978a: the length of the iterate

No theorem is wrong. Axioms of `move`, `iter_limC`, `iter_ample`, `iter_sets`: the usual three (`scratch/Ex.log`).

- `iter_ample`: if δ is ample, so is the length of the iterate along a regular uncountable θ above the number of functions of the structure, if the iterate is well-ordered. The only hypotheses are those that section 7 has already. `iter_limC`: the same for "closed limit of closed ordinals", for each such δ.
- `iter_sets`: the sets of the iterate are the sets of ordinals X, bounded in E, with X in L_E over the club filter, E the length. The condition on the length in `inner_level` is gone. It speaks about sets of ordinals only.
- The hypotheses can be met, with δ above θ, from one normal measure on all subsets (`met` [Lean]).
- The proof, as read: an ample δ has, below δ, codes of the long sequences that "ample" asks for (`exists_steps`). That m is such a code over the level d is one formula without parameters (`uni_steps`). By Łoś it passes to the iterate (`move`), and the constants are cofinal in the iterate (`exists_jc`). `move` needs the condition P at the place of q in the iterate as well; for "closed" this is `closed_jc`, proved first with two more levels. The words of the headers agree with the statements.
- Consequence (`club_iterate` [Lean]): for each structure of section 7 with ample δ, the club filter on θ satisfies `NormalAt` at the length of the iterate, if the length is above θ. This last condition always holds, since the constant κ lies above all θ seeds [hand]. So the iterate is again of the kind from which section 7 starts, as far as sets of ordinals go.
