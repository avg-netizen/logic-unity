# Combined audit, part 1: eleven lanes against the sentences of ROADMAP.md

23 December 2026, Claude lane (Opus 5.6). No module is changed, ROADMAP.md is not edited. Grades: [Lean] library module, [scratch] checked by Lean in `scratch/` only, [hand] argued here.

**What was read.** The statements and definitions of the theorems that ROADMAP.md names, and the notes. The proofs were not read line by line; Lean checks them, and `scratch/Ax.lean` prints the axioms. The base definitions of the test (`RoadCrossRootMainBenchDef`: `Level`, `Passes`, `Front`; `OfLang`) are by the author of this audit and are not judged here. None of the eleven lanes is.

## 1. Wrong in ROADMAP.md

**W1, line 86, `exists_flip`.** "the converse fails as soon as one subset of κ has no number" is false as written. The theorem asks for a subset of κ **in L_δ[V]** without a number, and that V is already normal for the sets with numbers; it then gives another V' ⊆ V for which the converse fails. Counterexample to the sentence: for ample δ with fewer than 2^κ elements the converse holds for all V, although for every V some subset of κ has no number (`flip_words`, `scratch/Flip.lean`) [scratch]. That a V as in the theorem exists is a sketch [hand] in the note of the lane.

**W2, line 43, `prd`.** The list of the seven relations is wrong. "1" is not one of them. "Indecomposable" is two relations, for sums (code 3) and for products (code 4). Seven is the right number.

## 2. Table

| Lane | Verdict | Remark |
|---|---|---|
| closed-sets | right, change of words (C1, C2) | section 3 |
| closed-axioms | right, change of words (C3) | section 4 |
| finite-language | right, change of words (C4) | the list has eight relations, "x is a mark" is missing; two restrictions of the patterns are missing; `tim_needed` needs a seed |
| test-content | right, change of words (C5) | `Types` is about nonempty sets; `names_out` is about worlds with infinitely many points |
| label-level | right, change of words (C6) | `lab_all` says that the minimal copies compare alike; "the same names" is `min_names` |
| names-forgotten | right | `front_iff` is for one world at a time |
| names-order-type | right, change of words (C7) | "its names" refers to the wrong calculus; the step to ACA₀ is right as [source + hand] |
| product-level | **wrong** in one list (W2), change of words (C8) | `prd_need` for "closed" needs a seed |
| closed-limits | **wrong** in one sentence (W1) | `ample_iff` needs δ > 0, which holds where it is used (κ < δ). `same_sets_iff` as stated. `limC_fails` is not cited in ROADMAP; it is about a family N, not about a measure |
| full-elementary | right, change of words (C9) | `los_all_iff`, `regular_*` as stated, with δ ample and δ > κ from the setting |
| pairs-module | right, change of words (C10) | "all laws except that every name becomes a mark" is exactly `Frame`; `Least` and `Clean` hold too |

No clause of these theorems was found to be empty. The theorems on L_δ[V] have a V that is normal for L_δ[V] as a hypothesis, as everywhere in that family.

## 3. closed-sets: the three questions and "passes all five parts"

- **`Cl` is stated on points only: yes.** 0 and 1 are in S; with p its last cut (a, b), p = a + b, b indecomposable, a least; with an indecomposable p its last factoring (x, m). `Last` and `Fac` quantify over points. No pattern and no name occurs, except that 0, 1 and the marks ω^(ω^j) are given as the values of fixed names. For the marks `mark_iff` is a recursive description without the number j.
- **`Iso` is the expected isomorphism: yes.** A bijection from S to S' that keeps all eight relations in both directions, for all elements of S. θ and the index orders may differ.
- **`Is` does not allow a partial copy.** It says that the set of all points of the copy is S.
- `Ca` is Carlson's condition with 0 and 1 added.
- **"Passes all five parts" is fair.** The clause "has a copy along ω" in `CP` makes part 1 empty along infinite index orders, but it is not needed. Without it the level still passes, part 1 is a real decision, and the copies are still exactly the finite closed sets with the same isomorphism theorem. For `Cl` this is `wkl_passes`, `mid_passes` [Lean]; for both closures, with the representation theorem, `clw_passes`, `clw_rep`, `clw_occurs` in `scratch/Clw.lean` [scratch], written before I had read `closed-axioms`. Only "every pattern occurs along an infinite order" needs the clause or the list.
- Missing in ROADMAP: `Types` fails for `clos` (`clos_not_types`; {0} is no copy). So `clos` can count by the second way of decision 7 only.

## 4. closed-axioms: the 17 conditions

- **Each condition is about the finite structure alone.** `Axs` has 32 clauses, all with quantifiers over `Fin n`, the seven relations of `Fs` and the order of the places. The only numbers are "z is place 0" and "o is place 1", that is, the first two places. `N` and `P` are first-order abbreviations. No ordinal, no name, no copy, no search. I compared the 32 clauses with the 17 numbered conditions of the note one by one; they agree.
- The two conditions on the format (`Fmt`) are about the code: each fact once with a sign, unused arguments ignored, "<" is the order of the places.
- **Check** [scratch, `Axd.lean`]: `axp_iff`, the list is equivalent to a proposition that Lean decides by running through the places, without `CP` and `minY`. In the library decidability of `Ax` is taken from `CP`, which does search; this concerns the program, not the definition. The direct program accepts the closed sets generated by 1, ω, ω^ω, a seed κ, κ+1, κ·ω [computation]. It rejects each change of one sign in the first four; many of these fail by the format only, so this is a weak test.
- "Written down before the proofs": the list was committed in `ab2ac86`, the modules in `cc05a1d`, and no line of the list was changed since.
- `ax_iff`, `ax_rep`, `wkl_occurs` say what ROADMAP says. "Long enough" is: infinite, or at least as many indices as the pattern has closed places after 1.
- Missing in ROADMAP: this is for `Cl` only, not for `Ca`, which is mentioned a few lines before.
- The limits in ROADMAP (read off the normal form; five basic predicates) are right and needed.

## 5. Changes for ROADMAP.md, old and new

**W1, line 86.**
Old: "the converse fails as soon as one subset of κ has no number (`exists_flip`)"
New: "the converse can fail: if V is normal for the sets with numbers and some subset of κ in L_δ[V] has no number, then some V′ ⊆ V is normal for the sets with numbers and not for those of L_δ[V′] (`exists_flip`); that there is such a V is only a sketch [hand]"
Also there, old: "For a closed limit δ, a V" New: "For a closed δ that is a limit of closed ordinals, a V"

**W2, line 43.**
Old: "with seven relations: <, sum, product, 1, indecomposable, "closed" for letters ω^(ω^f), and x^m = y for a letter x and a mark m."
New: "with seven relations: <, sum, product, indecomposable for sums, indecomposable for products, "closed", and x^m = y for a letter x and a mark m; letters are the points ω^(ω^f), and the patterns say "closed" of letters only."

**C1, line 43.**
Old: "and Carlson's weaker condition is carried along (`Ca`)"
New: "and Carlson's weaker condition, with 0 and 1 added, is carried along (`Ca`)"

**C2, line 43.**
Old: "for all regular uncountable θ (`clos_passes`), with finitely many patterns of each size;"
New: "for all regular uncountable θ (`clos_passes`), also if the class of patterns does not ask for a copy (`wkl_passes`), with finitely many patterns of each size; `Level.Types` fails, since a copy contains 0 and 1 (`clos_not_types`);"

**C3, line 43.**
Old: "a finite structure satisfies them iff it is the pattern of a finite closed set (`ax_iff`, `ax_rep`)"
New: "a finite structure satisfies them iff it is the pattern of a finite closed set in the sense of `Cl` (`ax_iff`, `ax_rep`; for `Ca` there is no list)"

**C4, line 43.**
Old: "order, sums, closed, 1, indecomposable, x·m = y for a mark m, and consecutive marks among ω, ω^ω, ω^(ω²), …; the patterns are decomposed and start with 1, with 'consecutive' decided for the given marks"
New: "order, sums, closed, 1, indecomposable, x·m = y for a mark m, "is a mark", and consecutive in the sequence 1, ω, ω^ω, ω^(ω²), …; the patterns are decomposed and start with 1, products occur with given marks only, and 'consecutive' is decided for 1 and the given marks"
Old: "Neither the products nor 'consecutive' can be left out"
New: "Neither the products (if there is a seed) nor 'consecutive' can be left out"

**C5, line 25.**
Old: "every finite set of points is a copy of a pattern"
New: "every nonempty finite set of points is a copy of a pattern"
Old: "With both, not all patterns can be names (`names_out`)."
New: "With both, in a world with infinitely many points some pattern has infinitely many copies, so not all patterns can be names (`names_out`)."

**C6, line 43.**
Old: "the minimal copies have the same names in all worlds with infinite index orders (`lab_all`)"
New: "the minimal copies have the same names in all worlds with infinite index orders (`min_names`) and compare alike (`lab_all`)"

**C7, line 23.**
Old: "For its **names alone** they are there, and low"
New: "For the **names alone** of the calculus with order, sums and marks they are there, and low"
Reason: "its" refers to the order calculus. For order alone the type is ω^ω·(1+type X) (`type_one`), and the principle is the single statement that ω^ω is a well-order (`one_iff` + hand), not ACA₀.
Old: "which was read in later papers only."
New: "which was read in later papers only; that the maps keep the order is proved in Lean, not written out in RCA₀."

**C8, line 43.**
Old: "are enough for recovery and none of the four can be left out (`four_iff`, `prd_need`)"
New: "are enough for recovery, and none of the four can be left out of this list ("closed" if there is a seed) (`four_iff`, `prd_need`)"

**C9, line 43.**
Old: "for every κ an ample δ is given for which M → M_I is not elementary, for every I with an element (`cst_not_elem`, `los_fails`)"
New: "for every κ > 0 an ample δ > κ is given, the same for all V, such that M → M_I is not elementary for any V that is normal for L_δ[V] and any I with an element (`exists_bad`, `cst_not_elem`, `los_fails`)"

**C10, line 115.**
Old: "whose marks are the first ordinals ≥₂ one fixed ordinal (`rising_action`)"
New: "whose marks are the first ordinals ≥₂ one fixed ordinal that no arrow moves (`rising_action`; "the first" is the definition `rung`)"

## 6. Not checked

- The proofs line by line, and the sources of the ACA₀ step (Girard, Hirst); I checked only that the [hand] step follows from `down`, `up` and the quoted theorem.
- Modules `RoadCrossRootMain…Pcl…` (closed sets with products), which came in during this audit.
- Whether the 17 conditions are independent of each other.

## 7. Checks

`scratch/Ax.lean`: 57 theorems and definitions of the lanes; `scratch/Axd.lean`: six of `closed-axioms`; `scratch/Clw.lean`, `scratch/Flip.lean`: the scratch theorems. All use at most `propext`, `Classical.choice`, `Quot.sound`; all four files end with EXIT 0. No official build, since no module was added.
