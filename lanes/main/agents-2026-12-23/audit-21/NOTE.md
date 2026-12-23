# Audit 21: five plain statement files, the first finite calculus for one measure, bounded formulas

23 December 2026, Claude (Opus 5.6). Commits 4407b3a, 6d1b13e, f33f0f2, 4a38d71, 52fa6c4 (plain files), eb88dbd (`measure-calculus`), f9da569 (`bounded-los`), and the new sentences in ROADMAP.md. No module, not EXPOSITION.md and not ROADMAP.md was changed. No theorem is false or empty. Checks in `scratch`: `NatStrict.lean`, `TowerJoint.lean`, `MoverLeast.lean`, `PairShort.lean`, each EXIT 0, at most `propext`, `Classical.choice`, `Quot.sound`.

## Wrong or misleading

1. **`NatSumKnown`: a bound inside the wrong quantifier.** The comment says that x and y have exactly one natural sum and that it is below H. The statement is `∃! z, NatSum x y z ∧ z < H`: it does not exclude a second natural sum that is H or more. This is the fault of `SeqOne` (audit 19) again. The stronger form is true and follows from `CountResults` alone [Lean, `natSum_strict`, `natSum_true`].
2. **`LongestTower`: the comment lacks a condition.** "The largest rank below ε₀ with at most n+3 rows is a tower of n letters ω" holds for tapes reached from the chain, as the statement says (`Few`). For all valid tapes it is false: a tape of the joint class with 4 rows has rank ω^ω, and the tower for n = 1 is ω [Lean, `four_rows`, from `power_short`].
3. **ROADMAP, row of stage 3: "patterns with moving maps have no least copies along ω".** Too general. `no_least_copy` is about one pattern. Other patterns with a mover have a least copy: two seeds, the first moved to the second [Lean, `mover_least`]. The same sentence stands in section 7 of the note of `measure-calculus`.
4. **`JointArith`: the comment promises more than the statement.** It begins "Which sums, products and powers of ranks of the class are ranks of it". Powers x^y with x < ε_(ω^ω) ≤ y are not covered. The exposition says that these are decided by a test on terms.

## The plain files

* **Names.** Every definition that is used resolves to the one a reader expects. The only double name among them is `tower` (`Plain.tower`: x, x^x, …; `PlainArith.tower`: letters ω). `Assembled` uses the first, `LongestTower` names the second in full. Both are right.
* **ℕ for an ordinal:** no case found.
* **Hypotheses that nothing is known to satisfy:** only `IfMeasure` and `IfRanked`. Both say so and are outside `RootResults`. `FiveRows` says in its comment that the half about `rootFive 3` and `rootFive 4` may be empty.
* **`SeqOneStrict`** has the bound at the right place.
* `JointPieces`: the comment says "two of its starting points"; the statement gives validity and ranks, not membership. Membership holds by the definition of `Joint`.
* `FiveRows`: the remark on six other tapes in the comment is not part of the statement (library: `six_free`).
* Everything else in the five files agrees with sections 3, 5, 6 and appendices B.8, C, E, F of the exposition: programs for runs, Hardy and fast-growing functions, parts, rows, counts, plays, the joint class, blocks and chains over a base, the two comparisons at one root, and the explicit tapes.

## `measure-calculus`

* **Names** are what a reader expects: a seed or 0, and a finite list of powers of ω. `Free` is "named by a function without parameters other than 0", and `named_iff_free` is an equivalence.
* **`Copy`**: the image of the pattern under one increasing map of the indices. **Least copy**: pointwise least among all copies. Both as expected.
* **`Moves`**: each partial map is part of the map of some increasing σ : I → I, with its own σ. So a mover is an inner map of the iterate that comes from the indices. Nothing asks for elementarity in another sense, and nothing relates two movers.
* **`agree` is built in**, as the note says: `nlt` mentions neither θ nor the index order nor the copy. The content lies in `nlt_iff`, that this one program is right.
* **Recovery** holds because a pattern contains the whole distance of each point to its seed (`marks_do_not_recover`). ROADMAP does not say this.
* **`not_along_nat`** refutes agreement on *which patterns with movers occur*. It does not refute agreement on the comparison of names.
* **`no_least_copy`** refutes a pointwise least copy for its pattern along ω, as named. By hand I also confirm the note: this pattern has no least copy along any infinite limit ordinal.
* The open question of the note on one mover has meanwhile been answered by `measure-calculus-2` (`one_mover`; statement read only).

## `bounded-los`

* **`Bdd`** is the usual class: every quantifier runs over the elements below a variable. The atom "the set b is large" may stand anywhere, for any variable. A quantifier over all large sets is excluded.
* **`Short`** asks that f < g and C(f,g) are relations of M, and that a function picks a witness for bounded statements below g_j(s). That largeness and all bounded formulas give relations is proved (`big`, `define`). `Long.short` holds with no extra hypothesis.
* **`Short.initial_part`**: θ regular, uncountable and above the numbers of functions of M on Ω and of N on Λ (not of the functions into A and B); both iterates well-ordered; one rule. The same as for `Long`.
* **`ladder_not_long`** says what is claimed: for θ + ω over the order structure M no structure `Long` has these sets, with any choice of functions. It fixes M; over a larger M it says nothing.
* **`next_level`.** "Closed" means: a limit, and every pair of its elements is enumerated below it. It is not empty: ℵ₁ and ℵ₂ are closed, ω is not [Lean, `two_closed`, `omega_not_closed`]. The theorem is about subsets of δ, definable over the level at δ with parameters below δ, for every predicate N. It is an inclusion.
* **Structures for `pairRule`.** The note says that none is given. Over a normal measure on all subsets of Ω there is one on every well-ordered A that begins with Ω [Lean, `pair_short`, from `every_rule` of audit 20]. So the theorem on initial parts is not empty for this rule, given a measurable cardinal. Such structures use all functions. Without large cardinals none is known to me.

## Docstrings to correct (`lean/LogicUnity/CrossRepo/`)

* `RoadCrossRootPlainRunNames.lean:31`: either `(∃! z, NatSum x y z) ∧ ∀ z, NatSum x y z → z < H` in line 32, or "exactly one natural sum below H" in the comment.
* `RoadCrossRootPlainRun.lean:83`: add "of a tape reached from the chain".
* `RoadCrossRootPlainRunJoint.lean:52`: add "not covered: x^y with x < ε_(ω^ω) ≤ y".

## For EXPOSITION.md (not edited)

* Appendix F, "Tapes with one root": the case that the second address is used up at equal numbers of rows is missing. Then the first is earlier only if it still has a call after its calls under rule 5 (`goesOn`).

## For ROADMAP.md (not edited)

* Row 3, last part: "some patterns with moving maps have no least copy along ω, and which patterns occur differs between ω and ω^ω".
* Row 3, first calculus: after "recovery of the shifts" add "(the distances to the seeds belong to the pattern)".
* Row 3, `next_level`: "every subset of δ definable over a closed level δ has a number before the next closed one"; add that this is one inclusion.
* Row 3: the sentences on `same_iff`, `below_iff`, `rankIso`, `card_pred_le`, `mitchell_iff_mem`, `absolute_of_few`, `no_absolute_of_rank`, `smaller_domain`, `Short.initial_part` and `ladder_not_long` agree with Lean.
* Row CROSS-ROOT: the five theorem names exist and prove what is said. The list "without a plain statement on purpose" agrees with appendix A of the exposition as a list of longer subjects. It is not complete: the exposition adds that single facts and most appendices are left out. "Among others" would be enough.

## Not checked

The proofs were not read line by line; for the plain files the statements were compared with the exposition, not the library theorems behind them. The formula `pairRule` was read as its semantic form `Op`. The comparison with J_α[U] and the source of Schindler and Zeman were not looked up. `measure-calculus-2` and the running lanes were left alone. No official build was run.
