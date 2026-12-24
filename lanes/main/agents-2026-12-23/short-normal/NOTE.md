# short-normal: a short first level on κ < κ', V normal at κ⁺ of L[V]

24 December 2026, Claude (Opus 5.6), subagent. ONE MEASURE (a), after `short-inside`. No safeguard stop. Grades: [Lean] built and replayed; [hand] argued here only.

## 1. What is missing

- **Regular κ' only.** `short_normal` asks that κ' = θ is a regular uncountable cardinal, as `short_inside` does. `short_sets` (section 2) holds for every κ' ≥ κ.
- **Short levels whose measure is not normal at κ⁺ of L[V]** are not covered (section 4). I have no example of such a level for which the statement fails, and none for which I can say that it is open.
- **Two reductions of that remaining case are [hand] only** (section 4, points 3 and 4). Point 3 has a longer proof and should be done in Lean before it is used.
- The lemma "a subset of κ in L[V] codes the short level" was not proved. It is not needed (section 3).

## 2. The theorems [Lean]

Throughout: V is a normal measure on κ for L_δ₀[V] with δ₀ ≥ κ⁺ of L[V]; V' is one on κ' for L_δ'[V'] with δ' ≥ κ'⁺ of L[V'].

- **`short_normal`.** Let κ < κ' = θ, θ regular and uncountable, δ < κ⁺ of L[V] a limit, and N the iterate of L_δ[V] of length θ. There is a limit e ≥ δ, e > θ, that depends on the first level only, such that for every such V' the iterate N is isomorphic to L_e[V'], with κ ↦ θ.
  No hypothesis on L_δ[V] in L[V'], none on well-foundedness, none on δ < θ (it follows), and no measure on all subsets.
- **`short_sets`.** For κ ≤ κ' and any δ < κ⁺ of L[V], the sets L_δ[V] and V ∩ L_δ[V] are elements of a level of L[V']. κ' need not be a cardinal and δ need not be a limit.
- **`wf_all`.** The iterates of L_δ[V] along all well-orders are well-founded, for every limit δ > κ. So point 3 of the task is answered: well-foundedness can be dropped, and it is dropped in `short_normal`. The statement of `wf_long` asks δ ≥ κ⁺ of L[V]; its proof works for all δ.
- **`collapse_mem`, `collapse_img`.** For X in a level of L[V], any V, the collapse of X, as a set of pairs, is in a level of L[V]. So are its image and the image of X ∩ V. X need not be extensional.
- **`short_not_long`.** See section 4.

## 3. How it is proved

Not by a code on κ. The image of the level under the iteration map takes its place.

1. In L[V] there is a map f of κ onto L_δ[V] (`exists_onto`). Take a longer level of V that contains f and the set L_δ[V].
2. By the theorem behind `two_kappas`, a stage of the iteration of this longer level is a level L_d[V'] with the same measure (`stage_in`; the length for V' is taken above the lengths of all stages). Let j be the map into this stage. It keeps bounded formulas and does not move the elements of κ (`cst_fix`).
3. So X = {j(x) : x ∈ L_δ[V]} is the set of the values of j(f) on κ inside j(L_δ[V]) (`img_set`), and it is in L[V'].
4. The collapse of X takes j(x) to x (`img_mos`). So L_δ[V] is its image, and V ∩ L_δ[V] the image of X ∩ V'.
5. `short_inside` does the rest.

**Does `rec_mem` give the collapse at once?** No. It asks for a set, given beforehand, that contains all values. The same method works without it: the parts of the collapse are recognised by a bounded property (`PC`), and at a limit one takes the union of all parts found so far (`exists_pc`).

## 4. Which short levels on κ < κ' are still open?

Those whose measure is normal for the level itself but not as far as κ⁺ of L[V], and stays so if V is changed outside the level.

**An example of such a level** [Lean, `short_not_long`]: let κ have a normal measure V on all its subsets. Then some small level L_d[V''] at κ, with well-founded iterates, is such that no W with the same level is normal at κ⁺ of L[W]. It is the level of `disagree_with_measure`: a set y in it is large for V'' and not for V, and a W that goes far enough would have to agree with V.

This shows only that `short_normal` does not apply to the level. It does not show that the statement is open or false for it; by point 3 below it should hold there. For a level with well-founded iterates and δ < θ the statement is known in these cases:

1. θ has a normal measure on all its subsets (`short_to_measure`) [Lean].
2. L_δ[V] and V ∩ L_δ[V] are in L[V'] (`short_inside`) [Lean].
3. **Some κ₀ < θ, not necessarily κ, has a V₀ that is normal at κ₀⁺ of L[V₀]** [hand]. Then every element of V' in L[V'] contains a closed unbounded subset of θ, and `short_first` applies to every short level below θ.
   - By `two_kappas`, for levels of V₀ of any length ≥ θ⁺, L_d[V'] is a stage b with κ_b = θ. Here b is not the first stage, since κ₀ < θ.
   - If b is a limit, a set of the measure of stage b contains κ_a for all a < b from some point on (`tail_iff`). These κ_a are closed and unbounded in θ (`kap_lt`, `kap_lim`).
   - b is not a successor a + 1. Otherwise θ = κ_{a+1} has at most as many elements as κ_a⁺ of L[V_a]. So it is enough that this ordinal is below θ.
   - Suppose it is not. Then in L[V_a], and by the proof of `short_sets` in L[V'], κ_a is mapped onto each ordinal below θ. By one more ultrapower step of V', κ_a would be mapped onto θ itself. This is impossible, because θ is a cardinal above κ_a.
4. Some W with the same level is normal at κ⁺ of L[W] [hand; `short_normal` for W].

**So what is left** is a short level that is not in L[V'], with no V₀ as in point 3 below θ and no measure on all subsets of θ. I know no example of this kind. Point 3 in Lean would be the natural next step; it needs the counting for successor stages and the step "not mapped onto θ", both new, and otherwise only library theorems.

## 5. What rests on whom

The modules on one measure used here (`RoadCrossRootMainPlain*`, `RoadCrossRootMainCoit*`): earlier Claude sessions. No Gemini result was used, and `gemini-measure-long-orders` was not opened.

**Checks.** `lean/LogicUnity/CrossRepo/RoadOneMeasureNormalShortCol.lean`, `RoadOneMeasureNormalShort.lean`, `RoadOneMeasureNormalShortRest.lean`: official build 3898 jobs, EXIT 0; kernel replay exit 0 for all three; axioms propext, Classical.choice, Quot.sound; no `sorry`. Logs in `scratch/`.

## 6. Texts

1. ROADMAP.md, "Open in ONE MEASURE (a)". Old: "and by hand if U is normal at κ⁺ of L[U]; for a regular cardinal κ′ it holds exactly if"
   New: "and, for κ′ regular and uncountable, if U is normal at κ⁺ of L[U] (`short_normal`) [Lean, N:short-normal]; for a regular cardinal κ′ it holds exactly if"
2. ROADMAP.md, same item. Old: "open is whether κ < κ′ alone gives this;"
   New: "open is whether κ < κ′ alone gives this if U is not normal at κ⁺ of L[U];"
3. ROADMAP-DETAILS.md. Old: "Open: whether κ < κ' alone puts these two sets into L[V']."
   New: "They are in L[V'] if κ ≤ κ', V is normal at κ⁺ of L[V] and δ < κ⁺ of L[V] (`short_sets`); so for κ < κ' the iterate is then L_e[V'], and it is well-founded without a hypothesis (`short_normal`, `wf_all`) [Lean, `RoadOneMeasureNormalShort`, `lanes/main/agents-2026-12-23/short-normal/NOTE.md`, no second reader yet]. Open: the same if V is not normal at κ⁺ of L[V]; such levels exist (`short_not_long`) [Lean]."
4. ROADMAP-DETAILS.md. Old: "By hand: the short first level for κ < κ' if V is normal at κ⁺ of L[V]; agreement of"
   New: "By hand: agreement of"
