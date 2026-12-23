# Audit 22: the levels of L[N], names for measures, patterns with moving maps

23 December 2026, Claude (Opus 5.6). Commits 89b6235 (`levels`), 20e685c and 3abdefe (`measure-names`, `-2`), 6318439 (`measure-calculus-2`, part 1), and the sentences on them in ROADMAP.md. No module and not ROADMAP.md was changed. No theorem is false or empty. Checks in `scratch`: `LevClub.lean`, `MinAll.lean`, `OrderType.lean`, each EXIT 0, at most `propext`, `Classical.choice`, `Quot.sound`.

## Wrong or misleading

1. **`levels`, section 6: "C_θ is the class of the subsets of θ that contain a club".** In Lean `clubs θ` has every set of ordinals that contains a club of θ, also sets with elements above θ. For levels above θ this is another predicate. It does no harm: the levels are the same at every stage [Lean, `lev_proper`]. So "over the club filter on θ" is right, but it needed this proof.
2. **"Up to θ the comparison says nothing about the measure" is right, but not complete.**
   - It holds one level further: L_α[C_θ] = L_α for α ≤ θ + 1 [Lean, `lev_low`; the note had it as hand]. So below θ the theorem says only that the iterate has the sets of L.
   - Above θ the right side does not mention the measure on Ω either. It depends on E and θ only.
   - `iterate_sets` speaks about the sets of the iterate, not about which of them are large. That is `Short.large_iff`: large iff in the club filter.
3. **`measure-calculus-2`, section 1.1: "minimal copies along ordinals above ω are finitely many, but no bound or program is given".** For patterns that occur along ω the same list serves. Along every α ≥ ω their minimal copies are exactly those along ω [Lean, `minimal_same`, `list_same`]. The sentence stays right for patterns that need more than ω.
4. **`measure-names-2`: "by published models both cases occur at rank zero".** These are relative consistency results. One model needs a strong cardinal, the other a supercompact one. Section 2 of the note names them; the status paragraph and the LOG do not.

## `levels`

* **`Def`** is the set of all subsets of X definable over (X, ∈, V) by any first-order formula with finitely many parameters from X. Each such class of elements of a level is a set (`lev_cut`). **`Lev`** is the usual recursion: the union of `Def` over the earlier levels, with `lev_zero`, `lev_succ`, `lev_limit`.
* **The predicate.** V is asked only of elements of the level. So `Def V (Lev V β)` is Def(L_β, ∈, V ∩ L_β), the usual L_α[V]. Levels depend only on V ∩ L_β for the earlier β [Lean, `lev_congr`].
* **"N as a class of sets of ordinals"** (`cls N`): y is in the predicate iff all elements of y are ordinals and the set of these ordinals is in N. For a family U of subsets of κ this is U ∩ L_α, as usual.
* **`Closed`, `Ample`: nothing circular.** `Closed` uses only Gödel's enumeration of pairs, `Ample` only `Closed` and lengths. Neither mentions T, N or L. The sequence of length D·D + 1 is the room the proof needs, so "ample" is a condition of the method, not a natural class. The examples are right: every uncountable cardinal, also singular ones, and cofinally many ordinals below each regular uncountable cardinal. 0 is ample for an empty reason, and then both sides of `same_sets` are empty.
* **`same_sets`** has one hypothesis, `Ample E`; N is arbitrary. It is about sets of ordinals bounded in E, not about all sets of L_E[N], and not level by level.
* **`Short.iterate_sets`** needs: the structure obeys `pairRule`; θ regular, uncountable and larger than the number of functions of M; the iterate along θ well-ordered; E ample and at most its length.
* **`measure_sets`** proves the rule and the well-order. It keeps the conditions on θ and the length, and assumes a normal measure on all subsets of Ω, so a measurable cardinal. Its hypotheses can be met with E above θ [Lean, `long`: J can be chosen as long as one likes]. So the part above θ is not empty, given a measurable cardinal.
* **Not the usual iterates.** The functions are all functions on Ω, as the note says. No theorem speaks about iterates of L_δ[U] by functions in L_δ[U].

## `measure-names`, `measure-names-2`

* **Mitchell's order.** `mitchell_iff_mem` is W ∈ Ult(V,U) for the reading of `classOf`: the element given by D contains A iff A ∩ x ∈ D x for almost all x. That every subset of Ω in the ultrapower is given by its parts is `set_of_family`. The ultrapower as a model is not in the library, so the last step to the textbook is by reading, as the note says.
* **Ω.** A well-ordered Ω with a normal measure has the order type of the cardinal #Ω [Lean, `order_type`]. So "the points below x" are the ordinals below x, as usual.
* **`rankIso`** is the usual o(U) = [x ↦ o(x)]: `height x` is the height of Mitchell's order below x.
* **`Absolute W w`:** w represents W over every U above W. If nothing lies above W, every name is absolute.
* **`greatest_iff`** asks that *no* segment carries two normal measures, not almost none. This is right for "extends all other names", since a name can be changed at one point. It is a statement about names, not about W.
* **The counts.** #Ω: at most so many measures above W always have a common name, and at most so many of the rank of W suffice in `absolute_of_few`. #Ω⁺: the bound on the rank, where one function gives the rank over all measures. 2^#Ω: the number of names, so the number of measures below one U; `no_absolute_name` is a count against it. Ranks lie below (2^#Ω)⁺.
* **Large cardinals.** All statements assume normal measures, and the notes say so. `no_absolute_name`, `no_absolute_of_rank` and `no_absolute_high` need more than 2^#Ω of them, and either common upper bounds or a linear order. No Lean theorem gives an example; those named are hand arguments from cited theorems.

## `measure-calculus-2`, part 1: what may be claimed

* **Input:** a number m of seeds and a finite list of movers, each a finite list of pairs of seeds.
* **Output of `minCopies`:** exactly the pointwise minimal copies along ω. The list is finite and complete, and it is a primitive recursive function of the input (`minCopies_iff`, `minCopies_primrec`). Every copy along ω lies above one on the list (`minCopies_below`). The list is empty iff there is no copy along ω [Lean, `list_empty`].
* **Other index orders:** if the pattern occurs along ω, the same list is right along every ordinal α ≥ ω [Lean, `list_same`]. If it needs more than ω, only finiteness is known.
* **Points instead of seeds:** by `moves_iff` one passes to the seeds. The program for points is not stated.
* **Not covered:** conditions between two movers, such as compositions; pairs that a mover must not have; structures with more than the order.
* **What the list does not give.** Finiteness holds for any set of tuples (Dickson) and says nothing about movers. The content is that the list is computable and does not depend on the index order. The members are not ordered or named, and a copy may lie above several. So the list does not replace the unique least copy where that is used to name a copy.
* **For the question to the user.** Decision 3 in ROADMAP.md says that a finite set of minima does not count as passing the test of unique least copies. A list can be a second score: "for patterns with moving maps that occur along ω, a complete finite list of minimal copies, computed from the pattern and the same along every infinite ordinal". It should not be reported as "least copies". For patterns without movers the least copy stays (`least_copy`).
* **`one_mover`** is right: nine seeds, one mover, copies and no least one along every infinite ordinal.
* The search is not practical, as the note says.

## Docstrings to correct (`lean/LogicUnity/CrossRepo/`)

* `RoadCrossRootMainCoitLevSame.lean`, comment of `measure_sets`, "the right side does not depend on Ω, J or the measure": true, but the bound on θ and the length of the iterate do; say so.

## For ROADMAP.md (not edited)

* Row 3, `same_sets`: right. Row 3, `Short.iterate_sets`: add "sets of ordinals bounded in E", "for structures that obey `pairRule`, θ regular, uncountable and above the number of functions, the iterate well-ordered"; and "for E ≤ θ this is L_E".
* Row 3, "missing": add "an example without a measurable cardinal" and "all sets instead of sets of ordinals".
* Row 3, names: the sentences agree with Lean.
* Row 3, patterns: the last sentence is right. New results of `measure-calculus-2` are not in the row: one mover suffices (`one_mover`), and the complete list above.

## Not checked

The proofs of `all_levels`, `step_def`, `pow_iff` and `canon_succ` were not read. The theorems of Apter and Cummings were not looked up. The hand remark that a rule enumerating L would give a weakly amenable measure over L was not checked again. Part 2 of `measure-calculus-2` was left alone; its note is in use, so the remark in point 3 stands only here. No official build was run.
