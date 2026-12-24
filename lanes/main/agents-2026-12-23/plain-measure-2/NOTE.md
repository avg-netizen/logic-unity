# plain-measure-2: ten more statements on one measure, from the same plain definitions

`RoadCrossRootMainPlainMore.lean` imports `RoadCrossRootMainPlainMeas` and one mathlib file. It adds 2 definitions and 10 statements, no proofs. `...PlainMoreBase.lean` compares notions with the library,
`...PlainMoreProof.lean` proves the 10 statements from the library. Notation: L_δ[V] is the structure (L_δ[V], ∈, V); "V is normal for L_δ[V]" is `NormalFor V κ δ`.

## Differences between words and Lean, hidden hypotheses, empty cases

**Clauses that say nothing**
1. `small_level_exists` ends with two clauses that hold for *every* countable κ > 0 and *every* V that is normal for a level: "κ has no normal measure on all its subsets" (`no_normal_countable`) and "countably many sets of V have
   empty intersection" (`tails_countable`: the final segments of κ do it). They are kept in `SmallLevel`, with a remark there, but they are not information about V. What the theorem says is the rest: κ < d countable, ω^d = d,
   V ⊆ L_d[V] normal, all iterates along well-orders well-founded, each element definable without parameters.
2. For δ ≤ κ, `NormalFor V κ δ` says little (as in the first file). In the statements on iterates κ < δ is hidden: in the library in "c is an element of A", here in "K is an element of L_δ[V] and equal to κ".

**Hypotheses that hide in a definition**
3. `Ample δ` is true for δ = 0. For δ > 0 it is ω^δ = δ (`ample_iff`). The plain statements say ω^δ = δ, which excludes 0. `LimC δ` is exactly δ = ω^(ω^a), a a limit (`limC_iff`), and contains δ > 0.
4. `NormalMeasure` of the library has closure under countable intersections as a field. The words "normal measure" do not say so. It follows from the plain conditions of `NormalAll` (`NormalAll.countable`; also κ > ω, `omega_lt`), and the
   two notions agree (`NormalAll.measure`, `ofZ_measure`, `normalAll_ofZ`). This closes the point "were not compared with another definition" of `../plain-measure/NOTE.md`.
5. `WfAll W κ d` ("all iterates are well-founded") quantifies over proofs that d is ample and W is normal. If one of them fails, it is true without content. In `small_level_exists` both are given, so nothing is lost. It is used only there.
6. "κ infinite" in `normal_up` and `unique_plus` is not needed: it follows from normality at κ⁺ (`plus_inf`). For finite κ both statements are empty.
7. `Sub1` (hypothesis of `condensation`) speaks about truth of bounded formulas in the universe of all sets, not in L_δ[V]. For a transitive set it is the same (`trans_sat`). The plain statement uses truth in L_δ[V].

**What the words could suggest and the statements do not say**
8. `condensation` uses no measure: V is any family of subsets of κ. All ordinals ≤ κ must be in X, so X has at least |κ| elements; for countable X and uncountable κ it is empty (there the lane `small-levels` has `condensation_move`).
   d is only known to be a limit, not to satisfy ω^d = d.
9. `unique_plus` says that V and V' have the same elements *in the levels*. Sets in V outside all levels are not compared.
10. `ultrapower_level`, `ultrapower_theta`, `compare_theta` assume that the iterates are well-founded. I found this for these δ only for countably complete V (`wf_of_common`, `wf_measure`; here `LevelIteratesWellFounded`), and for ω^δ = δ also from
    normality at a regular level at or above δ (`wf_level`; the first file states it for cardinals only).
11. `ultrapower_level` in the library does not say where κ goes; only `iterate_map` does. `ultrapower_theta` does not say it either, nor does the note. It is true that κ goes to θ; proved here, by comparing the two isomorphisms, and part of `UltrapowerTheta`.
12. For ω^δ = δ the new statements give for δ' only the form ω^(ω^a'); the earlier library theorems give ω^δ' = δ'.
13. `MapsElementaryCard` says nothing if cof ν = cof κ, for example, for regular κ, if ν is the κ-th cardinal above κ. Cofinalities are those of the universe. The library has the exact condition for Łoś's theorem for all formulas
    (`card_unif_iff`: no cofinal function κ → ν definable over the level); its note says that no cardinal is shown to fail it. So the case cof ν = cof κ is open, not refuted. For κ singular the condition is cof ν ≠ cof κ, not cof ν ≠ κ.
14. No statement constructs a normal measure. Statements with `NormalFor` at a level above κ⁺ have here only the examples that come from `NormalAll`.

Apart from these points I found no difference between the translated library theorems and their docstrings. Theorems that are not translated here were not checked for this.

## New definitions

| Words | Lean |
|---|---|
| Each quantifier of φ has the form ∀z (z ∈ x → …), x a free variable | `Bounded φ` |
| The subsets of the cardinal θ that contain a closed unbounded subset of θ | `clubSets θ` |

`bd_to`, `bd_of`: `Bounded` formulas are the formulas `Fm` of the library. `clubSets_eq`: `clubSets θ = clubZ θ` for infinite θ.

## The statements [Lean]

| Statement | Theorem | From the library |
|---|---|---|
| `NormalUp`: normal for L_{κ⁺}[V] gives normal for all levels | `normal_up` | `Stg.normal_up` |
| `OneMeasurePlus`: V, V' normal for L_{κ⁺}[V], L_{κ⁺}[V'] have the same levels and the same elements in them | `one_measure_plus` | `Stg.unique_plus` |
| `Condensation`, for ω^δ = δ, with witnesses for ∃y φ, φ bounded | `condensation` | `Stg.condensation` |
| `LevelIteratesExist`, δ = ω^(ω^a), a a limit, along each linear order | `level_iterates_exist` | `Dir.iter_isIter` |
| `LevelIteratesWellFounded`, V a normal measure for all sets and functions | `level_iterates_wf` | `Dir.wf_measure` |
| `UltrapowerLevel`: a well-founded iterate is L_δ'[V'] with δ' ≥ δ of the same form, κ goes to κ' | `ultrapower_level` | `Dir.iterate_map` |
| `UltrapowerTheta`: length θ > δ regular, uncountable: it is L_δ'[clubSets θ], κ goes to θ | `ultrapower_theta` | `Dir.ultrapower_theta`; κ to θ is new |
| `CompareTheta`: one of two such iterates is an initial part of the other | `compare_theta` | `Dir.compare_theta` |
| `SmallLevel` | `small_level` | `small_level_exists` |
| `MapsElementaryCard`: ν > ℵ₀ a cardinal, cof ν ≠ cof κ: all maps of an iteration along a well-order are elementary | `maps_elementary_card` | `card_map` |

`LevelIteratesExist` and `LevelIteratesWellFounded` were not on the list. They are there so that the next three statements are seen not to be empty if κ has a normal measure.

**In plain words, the hypothesis of `SmallLevel`:** some ordinal κ₀ has a family V₀ of subsets that does not contain ∅, is closed under the intersection of two sets, contains each subset of κ₀ or its complement, contains the final segments, and
makes each regressive function constant on a set of V₀.

## Comparison with the first file [Lean]

- `one_measure_of_plus`, `one_measure_level_of_plus`: `OneMeasurePlus` gives `OneMeasure` and `OneMeasureLevel`. The old hypothesis was: regular cardinals μ, μ' > 2^((2^κ)⁺). `same_of_plus`: any ordinals δ, δ' ≥ κ⁺ are enough, regular or not, equal or not,
  for the same conclusion `Same`. (The note of `condensation` claims the better bound only for δ = δ'.) Whether κ⁺ can be made smaller is not decided.
- `comparison_of_theta`: `CompareTheta` gives `Comparison` (an uncountable cardinal ν has ω^ν = ν, `card_eps`, so it has the form ω^(ω^ν), `eps_form`).
- `maps_elementary_of_card`: `MapsElementaryCard` gives `MapsElementary`.

So in a text for readers the four old statements can be replaced by the new ones.

## Not done

- `card_los` (Łoś's theorem for all formulas) is not stated, for the reason given in the first note: it needs functions with finite support and the product measure. `card_pi` (maps between the collapsed stages) is not stated separately.
- Left out of `Condensation`: the isomorphism is the collapse of X. Left out of `UltrapowerLevel`: V' ⊆ L_δ'[V'].
- `exists_not_ample`, `small_levels`, `names_theory`, `same_of_gen` are not translated.

## Checks

All main theorems use only propext, Classical.choice, Quot.sound (`scratch/Ax.lean`, `scratch/Ax.log`). No existing module was changed.

## Proposed text for ROADMAP (One measure)

"Statements from plain definitions, second part (`PlainMore`): one V for each κ from normality at κ⁺; condensation; iterates of L_δ[V] for δ = ω^(ω^a), a a limit, are levels, and those of length θ are levels over the club sets of θ, with κ ↦ θ; a countable
level with well-founded iterates; elementary maps for cardinals ν with cof ν ≠ cof κ. They contain `OneMeasure`, `OneMeasureLevel`, `Comparison`, `MapsElementary`. [Lean]"
