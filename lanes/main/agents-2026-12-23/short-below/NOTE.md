# short-below: all short levels below θ, if some κ₀ < θ has a long measure

24 December 2026, Claude (Opus 5.6), subagent. ONE MEASURE (a), after `short-normal`. No safeguard stop. Grades: [Lean] built and replayed; [hand] argued here only; [source, from memory] standard, not looked up.

"V is long on κ": V is a normal measure on κ at a length from κ⁺ of L[V] on (`Long`). θ = κ' is a cardinal above ℵ₀, regular where this is said. V' is long on θ.

## 1. What is missing

- **The rest is not decided** (section 4). It is now one definition, `ShortRest`, and the full statement is equivalent to it. I have neither a proof nor a counterexample, and I do not know whether its hypotheses can all hold together.
- θ regular and δ < θ are still assumed in `short_below`. Other κ' are not covered.
- The iterate N of length θ is assumed to be well-founded. `wf_all` does not help here, because V need not be long.

## 2. The theorems [Lean]

- **`short_below`** (point 1). Let some κ₀ < θ have a long measure V₀, θ regular and uncountable. Let L_δ[V] be any short level, δ < θ a limit, V normal for it on any κ, and N its iterate of length θ, well-founded.
  There is a limit e ≥ δ, e > θ, that depends on the first level only, such that N is L_e[V'], κ ↦ θ, for every V' long on θ. The second level is not moved. κ and κ₀ are not related, and V and V₀ need not agree.
- **`clubs_in`**, the reason: then every element of V' in L[V'] contains a closed unbounded subset of θ. θ need not be regular here, only a cardinal above ℵ₀.
- **`plus_lt`**: for V long on κ < θ and V' long on θ, the κ⁺ of L[V] is below θ. (θ a cardinal, regular or not.)
- **`succ_card`**, the count: κ_{a+1} has at most max(ℵ₀, |κ_a⁺ of L[V_a]|) elements.
- **`onto_down`**: for κ ≤ κ', V long on κ and V' long on κ', a map of κ onto e < κ⁺ of L[V] is in L[V'].
- **`short_other`** (point 3): if some W is long on κ < θ, every short level on κ with a well-founded iterate goes to the long measure on θ. This is `short_below` with κ₀ = κ, and it is stronger than the reduction in `short-normal`: W need not have the same level.
- **`all_iff_rest`** (point 2): see section 4.

**Consequence for `short_not_long`.** Its levels have a measure that goes no further, but there κ itself has a long measure. So by `short_other` the statement holds for them for every regular θ > κ, δ < θ. They are not examples of the open case.

## 3. How it is proved

1. Iterate a level of V₀ of length D, longer than everything in question. By the theorem behind `two_kappas` some stage b is a level of L[V'] with the same measure, and κ_b = θ.
2. b is not the first stage, since κ₀ < θ (`kp_start`).
3. b is not a successor a + 1. By `succ_card` θ = κ_{a+1} would have at most as many elements as κ_a⁺ of L[V_a], and by `plus_lt` this ordinal is below θ.
4. So b is a limit. A set of the measure of stage b contains κ_d for all d < b from some point on (`tail_iff`), and these κ_d are closed and unbounded in θ (`crit_clubs`).
5. `plus_lt`: otherwise, by `onto_down`, L[V'] has for each e < θ a map of κ onto e. All these maps are in one level of L[V']. One ultrapower step moves θ up and keeps κ, so the image of this statement gives a map of κ onto θ itself (`no_maps`). But θ is a cardinal above κ.

## 4. What is left

**The definition [Lean, `ShortRest`].** For θ regular and uncountable, V' long on θ, δ < θ a limit and V normal on κ for L_δ[V], if

- θ has no normal measure on all its subsets,
- no κ₀ < θ has a long measure, and
- L_δ[V] and V ∩ L_δ[V] are not both in L[V'],

then every well-founded iterate of L_δ[V] of length θ is a level L_e[V'], κ ↦ θ. **`all_iff_rest`**: the statement without the three conditions (`ShortAll`) holds exactly if `ShortRest` does.

**Is it a real case, or empty?** I do not know.

- For "empty" speaks the theory of mice: a mouse with one measure should be found inside L[V'] when it is shorter in the comparison [source, from memory].
- This does not carry over as it stands. That theory iterates with all functions definable over the structure; our iterates use only functions in the structure, and ask well-foundedness only for these.
  The two notions seem to differ: from memory, two such mice on the same κ that agree below κ are comparable without moving κ; but `same_length` [Lean] gives two small levels on one κ, of the same length, that disagree. So levels that are not mice in the strict sense may be among ours.
- **What would decide it, in the positive direction:** that a short level with a well-founded iterate, below a long V' on θ, is an element of L[V'] with its part of V. Then the case is empty.
  It is also enough that every element of V' in L_e[V'] is stationary; by `short_first` this is equivalent to the conclusion.
- **What would decide it, in the negative direction:** one short level with a well-founded iterate N = L_e[C] and an element of V' in L_e[V'] that misses a closed unbounded set. By the theorems here such a θ has no long measure below it and no measure on all its subsets, and the level is not in L[V'].

## 5. What rests on whom

The modules on one measure used here (`RoadCrossRootMainPlain*`, `RoadCrossRootMainCoit*`): earlier Claude sessions. No Gemini result was used, and `gemini-measure-long-orders` was not opened.

**Checks.** `lean/LogicUnity/CrossRepo/RoadOneMeasureBelowMap.lean`, `RoadOneMeasureBelow.lean`: official build 3899 jobs, EXIT 0; kernel replay exit 0 for both; axioms propext, Classical.choice, Quot.sound; no `sorry`. Logs in `scratch/`.

## 6. Texts

1. ROADMAP.md, "Open in ONE MEASURE (a)". Old: "open is whether κ < κ′ alone gives this if U is not normal at κ⁺ of L[U];"
   New: "it also holds, for κ′ regular and uncountable and a well-founded iterate, for every short level below κ′ if some κ₀ < κ′ has a measure U₀ normal at κ₀⁺ of L[U₀] (`short_below`) [Lean, N:short-below]; open is exactly `ShortRest`: no such κ₀, no normal measure on all subsets of κ′, and the short level not in L[U′];"
2. ROADMAP-DETAILS.md. Old: "Open: the same if V is not normal at κ⁺ of L[V]; such levels exist (`short_not_long`) [Lean]."
   New: "Levels whose V is not normal at κ⁺ of L[V] exist (`short_not_long`) [Lean]. If some κ₀ < κ' has a V₀ that is normal at κ₀⁺ of L[V₀], every element of V' in L[V'] contains a closed unbounded subset of κ' (`clubs_in`), and every short level below κ' with a well-founded iterate goes to L_e[V'] (`short_below`) [Lean, `RoadOneMeasureBelow`, `lanes/main/agents-2026-12-23/short-below/NOTE.md`, no second reader yet]. Open is exactly the definition `ShortRest` (`all_iff_rest`) [Lean]: no such κ₀, no normal measure on all subsets of κ', and the short level with its part of V not in L[V']."
