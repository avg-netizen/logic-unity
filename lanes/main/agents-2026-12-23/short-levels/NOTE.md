# short-levels: a short first level on κ against a second one on κ' > κ

24 December 2026, Claude (Opus 5.6), subagent. ONE MEASURE (a). No safeguard stop. Grades: [Lean] built and replayed; [hand] argued here only; [hand, sketch] not worked out; [source, from memory] standard, not looked up.

## 1. What is missing

- **The case itself is not proved.** It is reduced to one condition (section 3), and I have neither a proof of this condition without a further hypothesis nor a counterexample.
- **The missing step** is not well-foundedness (it is a hypothesis here) and not Łoś's theorem at δ. It is this: L[V'] need not be known to contain the short level, or its critical points (section 4).
- Only κ' = θ, an uncountable regular cardinal, with δ < θ. If κ' is regular only in L[V'], nothing here applies.
- That the critical points of the iteration are a guide in the sense of section 3 is [hand], from `tail_iff`.
- Section 5 is a sketch.

## 2. The statement

L_δ[V] is short: δ > κ is a limit, V is a normal measure on κ for this level, and δ < θ. The second level L_δ'[V'] is long: V' is normal on θ, and δ' ≥ θ⁺ of L[V'].

*Wanted:* the first level is iterated θ times and the second not at all; the iterate, if well-founded, is a level L_e[V'] with the same V', and κ goes to θ.

If both sides are iterated along a larger regular cardinal, they are comparable without any condition (`limit_compare_theta`). So the question is only whether the long side can stay where it is.

## 3. What is proved [Lean]

Let C = `clubSets θ`, the sets that contain a closed unbounded subset of θ. The iterate N of length θ is always L_e[C], with κ ↦ θ (`limit_ultrapower_theta`).

- **`short_first`, second part: N is L_e[V'], with κ ↦ θ, exactly if every element of V' in L_e[V'] is stationary in θ.** So this is the whole question. `short_to_measure` is the case where θ has a normal measure on all subsets; its elements are stationary (`measure_stationary`).
- **`short_first`, first part**, for any limit δ' > θ, long or short: C and V' have the same elements among the common sets, and then the same levels as far as both go, exactly if the common elements of V' are stationary.
- **`club_large`**: a closed unbounded subset of θ that is in L_d[V'] is in V', if V' is normal at the limit d > θ.
- **`short_of_guide`**: N is L_e[V'] if some level L_d[V'] contains a *guide*: a closed unbounded E ⊆ θ such that every set of C in L_e[C] contains E from some point on. The critical points of the iteration are such a set [hand]. No measure on all subsets of θ is needed.

## 4. What the known theorems give, and where they stop

- `limit_ultrapower_theta` gives N = L_e[C]. Here V' does not occur.
- `short_to_measure` gives C = V' on the level, but by way of a measure on all subsets of θ. Section 3 shows what this hypothesis is used for: stationarity only.
- `two_kappas` needs δ ≥ κ⁺ of L[V]. Then V is normal at all lengths and N can be continued. For short δ it cannot.
- **The step that is missing:** the critical points, or some other guide, are in L[V']. This would follow if L_δ[V] ∈ L[V'], because then the iteration can be carried out inside L[V'] [hand]. The case of close-a, section 3 (V normal at κ⁺ of L[V]) is of this kind.
- For L_δ[V] ∈ L[V'] in general I know only this way [hand, sketch; the theory of mice, source, from memory]: L_δ[V] is coded by a subset of κ that is definable over a level; this subset is then definable over L_e[C], so it is in L[C], and L[V'] and L[C] have the same subsets of κ. The definition may need unbounded quantifiers, and our ultrapowers, with functions in the structure only, keep the truth of bounded formulas. This is where Łoś's theorem would come in: for the *definition of the code*, not for the comparison.
- I therefore expect the statement to hold for κ < κ', and I have no counterexample. `short_same_kappa` does not carry over: there κ = κ', and every later stage moves κ up.

## 5. Two short levels, one look

- The first part of `short_first` covers a short second level on θ too: whether it can stay is decided by the same condition.
- **In general the second level cannot stay** [hand, sketch]. Under a normal measure on all subsets of some μ, a small elementary part of a long level collapses to a short level on some κ. By elementarity, its first ultrapower contains a short level on some κ' that lies strictly between κ and the image of κ. No stage of the iteration of the first level sends κ to κ'. So the second level has to be moved as well, and `limit_compare_theta` is then the right statement.
- Such a κ' is not a cardinal, so this does not touch the theorem of section 3.

## 6. What rests on whom

The modules on one measure used here (`RoadCrossRootMainPlain*`, `RoadCrossRootMainCoit*`): earlier Claude sessions. No Gemini result was used on purpose. Gemini's claim of today `gemini-measure-long-orders` has a title near this subject; I did not open it.

**Checks.** `lean/LogicUnity/CrossRepo/RoadOneMeasureShort.lean`, `RoadOneMeasureShortClub.lean`: official build 3890 jobs, EXIT 0; kernel replay exit 0 for both; axioms propext, Classical.choice, Quot.sound; no `sorry`.

## 7. Texts

1. ROADMAP.md, "Open in ONE MEASURE (a)". Old: "with further hypotheses (`short_to_measure`) [Lean], and by hand if U is normal at κ⁺ of L[U];"
   New: "with further hypotheses (`short_to_measure`) [Lean], and by hand if U is normal at κ⁺ of L[U]; for a regular cardinal κ′ it holds exactly if the elements of U′ in the level reached are stationary (`short_first`), and it holds if a guide, such as the club of critical points, is in L[U′] (`short_of_guide`) [Lean, N:short-levels];"
2. ROADMAP-DETAILS.md. Old: "is a level L_e[V'] with the same V' (`short_to_measure`)."
   New: "is a level L_e[V'] with the same V' (`short_to_measure`). For a regular uncountable κ' > δ, without a measure on all subsets, the iterate is L_e[V'], with κ ↦ κ', exactly if every element of V' in L_e[V'] is stationary in κ' (`short_first`). This holds if some L_d[V'] contains a closed unbounded E ⊆ κ' that lies, from some point on, in each set of the club filter in the iterate (`short_of_guide`) [Lean, `RoadOneMeasureShort`, `RoadOneMeasureShortClub`, `lanes/main/agents-2026-12-23/short-levels/NOTE.md`, no second reader yet]. Open: whether L[V'] always contains such an E."
