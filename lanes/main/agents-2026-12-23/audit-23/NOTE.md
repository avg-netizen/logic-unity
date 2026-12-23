# Audit 23: a measure for the sets of its own hierarchy, order and addition, the page on stage 3

23 December 2026, Claude (Opus 5.6). Commits fc038cc (`inner-measure`), f9e684e and 203fe92 (`measure-calculus-2`, addition), and `lanes/main/stage-3/EXPOSITION.md` as of 6ff13ff. No module, not the page and not ROADMAP.md was changed; one marked remark was added to `../inner-measure/NOTE.md`. No theorem is false or empty; one definition on the page is wrong. Checks in `scratch`: `InnCheck.lean`, `LevLift.lean`, `OneMap.lean`, `NoChoice.lean`, each EXIT 0, at most `propext`, `Classical.choice`, `Quot.sound`. `scratch/stmts.py` prints the statement of every name in brackets on the page.

## Wrong or misleading

1. **Page, section 7: the definition of "closed" admits ω, Lean's does not.** The page: "a limit and Gödel's enumeration of pairs maps it onto the pairs of its elements". For the usual enumeration ω has this property. In Lean the pairs are enumerated at the limit ordinals only (`g`, `Closed` in `CoitSigPair`): each pair of elements of δ must occur at a *limit* below δ. ω is not closed [Lean, `omega_not_closed`, audit 21]. So `next_level` is stated on the page for δ = ω, where Lean does not prove it. Better: "a limit, and each pair of its elements is enumerated at a limit ordinal below it (the project enumerates the pairs at limit ordinals only, so ω is not closed)". `LimC` and the results on levels are not affected.
2. **Page, section 9: the list of differences to the classical theorem is not complete.** Missing:
   - *The iterates.* They are built from finitely many seeds and functions κⁿ → δ with a number. That this is the iterated ultrapower of L_δ[U], taken step by step with limits, is not proved. `sumIso` gives the steps for the structure on κ, not for the sets of ordinals above it.
   - *The level reached.* That the sets of the iterate are those of a level L_E over the club filter is proved for ample E only. Whether the length of the iterate is ample is not known. So "the iterate is a level" is known up to δ, for ample δ (`inner_level`), not to its end.
3. **Page, section 9, item 4: "Here they are proved only when any countably many large sets have a common point."** Section 5 of the page has another case: iterates of iterates (`iterable_iterate`), where this condition fails (`iterate_not_common`). For the structures of section 7 the sentence is right.
4. **Page, introduction: "in a module whose name begins with `RoadCrossRootMain`".** Two names are elsewhere: `exists_mitchellLT_iff_concentrates_on_measurables` (`MeasureDependentMitchell`) and `stageAgreed_of_limit` (`DotMeasureGuardedComparison`). The two names from audit folders are marked.

## Weak

1. **"Finitely many j do not suffice" says less than is true.** No single j can be left out: for each k some map keeps the order, sums, 1, every seed, the closed points and all maps x ↦ x·ω^(ω^j) with j ≠ k, and is not a shift [Lean, `each_needed`]. It doubles the coefficient of ω^k in the exponents.
2. **"None of the last three conditions can be omitted".** Right. But for the point 1 the example goes from the iterate along I to the one along I with a new first index (`bottom_map`); the other two are maps of one iterate into itself. For finite I and maps of one iterate into itself that keep the order, the condition on 1 follows from the others [hand]: 1 and the seeds go to nonzero closed points in increasing order, and there are only as many of these. Whether *sums* can be omitted is open, as the lane's note says; the page does not say it.
3. **Page, section 9, item 3** does not name a step by hand: T is built over the class of all sets whose part below κ is in U (`lift`), not over U. This is now settled: the levels are the same at every stage [Lean, `lev_lift`], so `numb_level` holds for U itself [Lean, `numb_level_own`].
4. **Page, section 3: "It has no definable choice"** (the structure on the natural numbers) had no theorem and no mark. It is true [Lean, `linear_no_choice`].
5. **Page, section 9, "absolute names":** also open is the case of more than 2^|Ω| measures of one rank without common upper bounds. With them, the theorem says that *some* W has no absolute name, not which.
6. **Page, state line:** "have not been audited yet", and "Not yet covered by an audit" in section 8, can go.

## `inner-measure`

* **`IsMeasure` against "U is a normal measure on κ in L_δ[U]".** Fields `inter`, `ultra` and `normal` speak only of sets and functions with a number below δ. `tail` speaks of all a < κ; these sets have numbers. Other sets in U play no part. For ample δ, "with a number below δ" is "in L_δ[U]" for subsets of κ [Lean, `numb_level_own`]; for functions this goes through their codes [hand].
* **κ-completeness is a consequence**, not an assumption (`IsMeasure.complete`): for each a < κ and each sequence of subsets of κ whose code has a number below δ. The proof applies `normal` to the least index whose set is missed. Sequences without a number are not covered, as it should be. Diagonal intersections are not stated; pressing down is the form used.
* **κ > ω is not assumed and need not be:** it follows, and the limits are unbounded in κ [Lean, `omega_lt`, `limits_unbounded`].
* **`LimC`:** δ is closed and closed ordinals are cofinal in it. It is used to go from a definition over one closed level to a number below the next. "δ may be countable" is right for the definition; the only examples have κ measurable.
* **`inner_iff`.** From left to right it has content: amenability, uniform pressing down with parameters, and closure under composition are proved. From right to left it is close to reading off the fields, since the functions, the relations and the filter on numbered sets are prescribed. It does not say that U is a measure if *some* structure exists on κ.
* **`innerShort`, `innerShort_obeys`:** hypotheses `LimC` and `IsMeasure` only.
* **`inner_initial`:** `LimC` and `IsMeasure` for both; θ regular, uncountable, above |δ| and |δ'|; both iterates along θ well-ordered. δ need not be ample. `inner_initial_of_size` needs θ above the numbers of functions only, so δ ≥ θ is allowed. The conclusion is about order, sets with a number, and which of them are large.
* **`inner_sets`** adds: E ample and at most the length. With |δ| < θ no E above θ + 1 is known to qualify, so there it is only known to speak of L. **`inner_level`** and **`normal_long`** are the case with content: δ ample and above θ, few functions, given a normal measure on all subsets.
* **By hand between this and "the shorter iterate of L_δ[U] is an initial part of the longer one":** functions and their codes; L_δ[U] = J_δ[U]; the two points under 2 above; all sets instead of sets of ordinals. Assumed: well-ordered iterates.

## `measure-calculus-2`, order and addition

* **Names** mean what a reader expects: a finite list of terms seed·ω^δ and ω^δ, δ < ω^ω, read as their sum. Every point of every iterate of the structure *without parameters* has one (`all_named`). The constants are the ordinals below ω^(ω^ω), not all ordinals below θ.
* **The relations.** `sumDecided` is about the relations that respect the types of a finite game. That all relations definable from < and + are among them follows from `formula_mem`, `plus_choice` and `add_mem`. The converse is by hand, as the note says; the page does not claim it.
* **Comparison** (`cmp_iff`, `pt_eq_iff`): right for every regular uncountable θ and every linear order of the indices, by one program that does not see θ.
* **Shifts** are the maps given by increasing maps I → J; they rename the seeds (`ext_name`).
* **Recovery** (`recover_plus`) is an equivalence for arbitrary maps between the iterates along I and J. Order is not a hypothesis; it follows. "Closed" is a property inside the iterate, but it refers to all maps x ↦ x·ω^(ω^j) at once.
* **What `finite_not_enough` refutes:** recovery from order, sums, 1, all seeds, the closed points and the maps with j < N, for each N; so from any finite set of j. The closed points are kept in the full sense. `each_needed` extends this to every set of j that is not all of them.

## The page: what was compared and is right

All hypotheses in sections 2 to 6 and 8 agree with Lean, among them: well-ordered Ω where the page says so and only there; θ regular, uncountable, above the numbers of functions; well-ordered iterates; `rich`; the example rule of section 6 (it is `turn`); three seeds in `tower_iff` for r = 1; "at most r + 1 seeds". "Known" stands at standard facts only. The order of the quantifiers in section 4 is right (`size_needed`: for every measure there are two selections).

## For ROADMAP.md (not edited)

* Stage 3, one measure: "the shifts are recovered from sums, 1, the closed points and all maps x ↦ x·ω^(ω^j); none of these maps can be left out [Lean]".
* Target ONE MEASURE (a): name the two missing points under 2 above. They are part of "the usual form".

## Not checked

The proofs line by line; the axioms of the modules beyond the lanes' own logs; the published sources cited in the notes; the facts marked "known" (read only, no source opened); kernel checks; no official build was made, since no module changed.
