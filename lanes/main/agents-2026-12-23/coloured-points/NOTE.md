# coloured-points: order, limits and points in the iterates of one measure

Structures: the iterates M_I = `SIter hE H I` of (L_δ[V], ∈, V) along a linear order I, points κ_i. Hypotheses everywhere: `Ample δ`,
`NormalAt V κ δ`. The world of I is `KI hE H I`, the elements of the image of κ in M_I, ordered by membership, with two colours: "x is a
limit" (`Der 1`; for ordinals `der_one`: a limit in the usual sense, 0 is none) and "x is a point". Patterns are words over
(limit?, point?); a copy is an increasing tuple with these colours.

## Weak points first

1. **Recovery (part 5) fails whenever it says something.** With the maps that come from the index orders as embeddings, `Recover I J` holds iff
   there is no increasing map I → J (`lim_recover`); then both sides are empty.
2. **Parts 2, 3, 4 are not for all linear orders I.** They hold exactly for the *good* I: finite, or beginning with a copy of ω. For ℤ, ℚ, ω*
   they fail, and so there is no `Uniform` program over all worlds, only one for all good I.
3. **The calculus uses little of the measure.** What the proofs of parts 1 to 4 need is that the points are limits of limits, and that next
   elements and next limits exist (`Grid`). [hand] Any increasing sequence of multiples of ω² in an ordinal closed under + ω gives the
   same words, names and program. The measure enters through the maps, that is through part 5, the part that fails.
4. The closed form κ_j + ω·a + b is proved for well-founded M_I (as positions in the image of κ). For other I the names are given by "next
   element" and "next limit" (`lim_value`), without addition inside M_I.
5. The condition on the sets, `compare_iff_rule`, is near to a reformulation: in one direction the names are the words themselves. It says what
   has to be found for a given set, and does not find it. The only example with points is the set of limits.
6. The set in `points_matter` is made for the purpose (it contains a set K of numbers, r.e. and not computable, above every limit).
7. `facts_short` is for maps of the image of κ in one well-founded M_I to itself.

## Which part holds for which I

| Part | Holds for | Name |
|---|---|---|
| 1 occurrence | all linear orders I, one program with input (word, number of elements of I or "infinite") | `lim_occ`, `lim_occ_prog` |
| 2 least copies | exactly the good I | `lim_least` |
| 3 comparison | exactly the good I; one program `limT` for all of them | `lim_compare`, `lim_tests` |
| 4 agreement | all pairs of good I, J; for I with itself exactly the good I | `lim_agree`, `lim_agree_self` |
| 5 recovery | exactly the pairs without an increasing map I → J | `lim_recover` |

Good: all well-orders (`good_wo`), so all finite orders and the empty one; ω followed by any linear order (`good_omega`). A good nonempty I has a
least element (`good_least`), so ℤ, ℚ, ω* are not good. Well-foundedness of M_I is not used in this table.

Nothing in the table holds by definition only, except the "if" direction of part 5, which is empty. That embeddings carry copies (`lim_emb`)
needs an argument for "is a point": a point κ_j is in the range of the map of σ only if j is in the range of σ (`pt_range`).

## Occurrence

A word occurs along I iff the letter "no limit, a point" is not in it and I has at least as many elements as the word has points. In place of the
program for each world from Higman's lemma there is one program for all worlds.

## Names in closed form

Names (j, a, b): start (0, 0, 0); the letter "neither" gives (j, a, b+1), "limit, no point" gives (j, a+1, 0), "limit, point" gives (j+1, 0, 0).
Order: lexicographic. Value (`val_typein`, `lim_closed`):

* j > 0: κ_j + ω·a + b, with κ_j the j-th point (j = 1 the first);
* j = 0, a > 0: ω·a + b;
* j = 0, a = 0: b − 1 (the name (0, 0, 0) is the place before all elements).

## What is missing for recovery

Maps that carry copies = increasing maps that keep limits and points, in both directions (`lim_carries`). Each gives an increasing map σ of the index
orders by its values at the points (`carries_index`).

* First gap: n ↦ n + 1 on the numbers below ω, identity above, carries copies. So "x is the least element" and "y is the next element after x" are
  missing, and in the same way "y is the next limit after x".
* With these (`Respects`) a map that carries copies agrees with the map of σ at all named elements κ_j + ω·a + b, for good I (`named_agree`).
* That is all (`facts_short`): the map that sends α to ω² + α for ω² ≤ α < ω³ and is the identity elsewhere respects everything so far and does
  not come from any σ.
* [hand] What is enough: the facts x = F(κ_{i₁}, …, κ_{iₙ}) for all functions F in L_δ[V], since every element of M_I has this form.
  Then recovery is nearly the definition of the maps, and the facts are not finitely many. Whether a finite list is enough for smaller
  worlds (only the elements named by a given calculus) is the question that addition poses next.

## Other sets in place of the limits

"Computable" has no meaning for sets of ordinals beyond ω. The condition is on names:

* `compare_iff_rule` [Lean]: for every coloured order, names can be compared by a program iff there is a computable rule for names (`IsRule`): a
  computable type of names, a computable step "next element of colour c", a computable order, values. A rule that is the same for several worlds gives
  one program for them and their agreement (`greedy_tests`, `agree_of_tests`). For limits and points the rule is `lim_rule`.
* Necessary: computable below ω (`words_compare`), and above any element that is the first of its colour, so above the first point
  (`above_compare`, `shift_compare`).
* **Counterexample, `points_matter`**: one X in L_δ[V], X = {even n} ∪ {λ + n : λ < κ a limit, n ∈ K} with K r.e. and not computable. It is computable
  below ω; without the points names can be compared along every I; with the points along no nonempty I. So the condition has to be asked for the
  set *and the points* together. (Audit 32, `late_compare`, has the case where already the order with the set alone fails above ω.)

## Theorems (all [Lean]; at most propext, Classical.choice, Quot.sound)

| Name | Module `…MeasCol*` | Statement |
|---|---|---|
| `greedy_least`, `greedy_occ`, `greedy_tests` | Greedy | From a rule for names: least copies with their names, occurrence, comparison by a program that does not depend on the world. |
| `grid_greedy`, `grid_le` | Grid | Orders with "next element", "next limit" and points that are limits of limits have the names (j, a, b), if I is good. |
| `der_unb`, `pt_const` | Iter | Below κ there are multiples of ω^k above every ordinal; a bounded condition that can be solved below κ can be solved below each point. |
| `ki_grid` | Iter | The image of κ in M_I is such an order, for every I. |
| `coloured_points` | Main | The table above in one statement. |
| `lim_closed` | Main | The closed form in well-founded M_I. |
| `shift_lev` | Set | {λ + n : λ = 0, n ∈ E, or λ a limit, n ∈ K} is in L_δ[V] for r.e. E and K. |
| `shift_nth` | Set | Above each limit of M_I the image of this set is K. |
| `points_matter` | Set | See above. |
| `lim_recover` | Level | See above. |
| `named_agree`, `facts_short` | Rec | See above. |

Files: `lean/LogicUnity/CrossRepo/RoadCrossRootMainMeasCol{Greedy,Grid,Iter,Level,Name,Set,Rec,Main}.lean`; axioms: `scratch/Ax.lean`.

## Proposed text for ROADMAP.md, ONE MEASURE (b)

> Order with limits and points (`coloured-points`, [Lean, not audited]): occurrence by one program for all I, from the number of elements of I;
> least copies, comparison and agreement exactly for the I that are finite or begin with ω, with one program; names κ_j + ω·a + b
> (`coloured_points`, `lim_closed`). Recovery of the maps of the index orders fails whenever there is one (`lim_recover`), also with "next
> element" and "next limit" as facts (`facts_short`). A fixed set can be used iff there is a computable rule for names (`compare_iff_rule`);
> a set can be harmless without the points and not with them (`points_matter`). The measure is used only through the maps.
