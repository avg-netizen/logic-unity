# The levels J_α[V], and measurable cardinals (23 December 2026)

Modules `RoadCrossRootMainPlainJ` (definitions and statements only), `...PlainJTerm`, `...PlainJCert`, `...PlainJRec`, `...PlainJForm`, `...PlainJLev`, `...PlainJThm`, `...PlainJJump`,
`...PlainJMeas`. No existing module was changed. Everything here is [Lean] unless marked. Not audited; nobody but the author has read the definitions.

## Weak or missing, first

- **ω·δ = δ is proved sufficient, not necessary.** J_δ[V] = L_δ[V] holds for every class V if ω·δ = δ. In the other direction there is only this: J_{d+ω}[∅] ≠ L_{d+ω}[∅] whenever d > 0
  and ω·d = d (`levels_differ`). So "δ is a limit" is not enough. Nothing is proved for the other limits, for example δ = ω·2 or d + ω·2; I expect a difference there too [conj].
  The condition is not literally necessary: at δ = 0 and δ = ω the levels agree (both are V_ω for δ = ω) [hand].
- **The theorems for J-levels are transfers.** `one_measure_J` and `condensation_J` come from the theorems for L-levels through J_δ[V] = L_δ[V]. The hypotheses are read in the level at κ⁺ or
  at δ with ω^δ = δ, where the two levels are the same set. Condensation at other J_α[V], which the fine structure literature uses, is not covered. No fine structure is done: no projecta, no Σ_n
  condensation, no uniform Σ₁ well-order.
- `condensation_J` has L_δ[V] with ω^δ = δ, V a family of subsets of κ, and X containing all ordinals ≤ κ, as `Condensation` has.
- The step theorem `Jh.kj_pow` (Lemma 1.4 of the source for these levels) needs V ⊆ J_{ω·γ}[V]. The source has the hypothesis A ∩ V_{rk(U)+ω} ⊆ U.
- The second part of the measurable cardinals is the classical theorem, with the classical proof. New is only that Lean has it for the definition used here. Whether another Lean library has it was not
  looked for. No such cardinal is proved to exist, and nothing is said about consistency strength.

## Source and indexing

R. Schindler, M. Zeman, *Fine structure*, Handbook of Set Theory, draft of 11 September 2006, https://www.math.uci.edu/~mzeman/RTG-2010/GSS-2012/finestructure.pdf, Definitions 1.1 and 1.6.

- `Rud V`: the functions rudimentary in V: projections, x ∖ y, {x, y}, composition, ⋃_{y ∈ x₀} g(y, x₁, …), x ↦ x ∩ V.
- `RudCl V U` = rud_V(U ∪ {U}): the values of these functions at arguments from U ∪ {U}.
- `J V δ`: the union of rud_V(J_β[V] ∪ {J_β[V]}) over β = ω·γ with β + ω ≤ δ. `j_clauses` proves the three clauses of the source: J_0 = ∅, J_{β+ω} = rud_V(J_β ∪ {J_β}), unions at limits
  of limits.
- **The index runs over limit ordinals**, as in the source; at other δ the Lean definition gives the level of the largest ω·γ ≤ δ. Jensen's J_α is this J_{ω·α}. If ω·δ = δ, both indexings give the
  same level at δ, so the choice does not matter where the theorems speak.

mathlib has no measurable cardinals (searched in its folders for set theory, order and logic only). It has `CardinalInterFilter`, which is used here.

## Theorems

| Statement | Says |
|---|---|
| `LevelsAgree` (`levels_agree`) | J_δ[V] = L_δ[V] if ω·δ = δ, **for every class V**; for example if ω^δ = δ, so at every uncountable cardinal |
| `levels_differ` | J_{d+ω}[∅] ≠ L_{d+ω}[∅] if d > 0 and ω·d = d |
| `Jh.kj_pow` | the subsets of J_{ω·γ}[V] in the next level J are the definable ones, if V ⊆ J_{ω·γ}[V] |
| `normalIn_J` | "normal measure on κ for the sets and functions in J_δ[V]" is the notion with L_δ[V], if ω·δ = δ |
| `OneMeasureJ` (`one_measure_J`) | if V and V' are normal on κ for J_{κ⁺}[V] and J_{κ⁺}[V'], then J_α[V] = J_α[V'] at every index α = ω·γ, and V and V' have the same elements there |
| `CondensationJ` (`condensation_J`) | ω^δ = δ > κ, V a family of subsets of κ, X ⊆ J_δ[V] contains the ordinals ≤ κ and witnesses for bounded formulas: then (X, ∈, V) is isomorphic to J_d[V], κ < d ≤ δ, the same V, and ω·d = d |
| `MeasurableIff` (`measurable_iff`) | an ordinal κ has a normal measure on all its subsets iff κ is a measurable cardinal: uncountable, with a nonprincipal ultrafilter on a set of size κ that is closed under intersections of fewer than κ sets |
| `OmegaDiffers` (`omega_differs`) | at ω: there is such an ultrafilter on ℕ (closed under finite intersections), and no normal measure in the sense used here |

In `MeasurableIff` the ordinal κ is not assumed to be a cardinal, nor uncountable; both are proved from normality. This is why ω has to be left out of "measurable", and it is, by "uncountable".

## Proofs

- **Both inclusions come from one theorem** (`rec_sub`): let K be an increasing sequence of sets, K_{α+1} = F(K_α), unions at limits, and let M be a hierarchy in which each class is definable enough to be an
  element of the next (`Hi`). If at limits of limits M contains F(u) for its elements u and defines "y ∈ F(u)", then K_δ ⊆ M_δ whenever ω·δ = δ. It is used with K the J-levels and M the L-levels, and the
  other way round. The condition ω·δ = δ gives the room: the sequence (K_β)_{β<α} appears at the stage ω²·(α+1) of M.
- **F is definable** by certificates: a function rudimentary in V is a term, and the value of a term is certified by a set of triples (term, argument, value) that is closed downwards under the rules. For the step
  of L, formulas are written as terms (`fd_eq`). No hypothesis on V is needed.
- **Difference at d + ω.** The truth relation of L_d is an element of L_{d+2} and not of L_{d+1} (`truth_mem`, `truth_not`). It is a subset of J_d = L_d; if it were in J_{d+ω}, it would be definable over
  J_d. For this, "z ∈ f(x)" is a bounded formula for each term f, by substitution of terms in bounded formulas.
- **Uniqueness for J**: for a given γ take δ = ω^ω·(γ+1). There ω·δ = δ, so V and V' have the same elements in J_δ[V] = L_δ[V] by the theorem for L; and the J-levels below δ depend only on V ∩ J_δ[V]
  (`kj_local`).
- **Condensation**: the closed ordinals ω^(ω^a) are cofinal in the ordinal d of the collapse, hence ω·d = d.
- **Measurable.** From normal: fewer than κ sets have a large intersection by the diagonal intersection; κ is a cardinal, since otherwise κ is a union of fewer than κ points. From an ultrafilter U on A:
  "less at U-almost all points" is well-founded; take a least f : A → κ not bounded by any ξ < κ on a set of U; V = {x ⊆ κ : f⁻¹(x) ∈ U}.

## Checks

Official build with `tools/build.sh`: 3795 jobs, EXIT 0 (`scratch/build-summary.log`). `scratch/Ax.lean`: each statement is matched with its proof; axioms of the nine theorems: at most propext,
Classical.choice, Quot.sound (`scratch/Ax.log`).
Each file was also checked alone in `scratch/` (`chk.sh`, logs). No sorry, no native_decide.

## Proposed changes (not made)

**Page `lanes/main/stage-3/EXPOSITION.md`.**

1. Section 1, after the definition. Old: "A normal measure on *all* subsets of κ is normal at every δ [`all_levels`]; if there is one, κ is a measurable cardinal *(known)*."
   New: "A normal measure on *all* subsets of κ is normal at every δ [`all_levels`]. An ordinal κ has one if and only if κ is a measurable cardinal: uncountable, with a nonprincipal ultrafilter closed under
   intersections of fewer than κ sets [`measurable_iff`†]." The next sentence, "Nothing here proves that such measures exist", stays.
2. Last paragraph on open points. Old: "The literature mostly uses the levels J_α[U]; that they agree with L_α[U] at the δ used here is known but not checked *(hand)*."
   New: "The literature mostly uses the levels J_α[U], closed under the functions rudimentary in U. If ω·δ = δ, so in particular if ω^δ = δ, then J_δ[U] = L_δ[U] [`levels_agree`†]; just after such a δ the
   two hierarchies can differ [`levels_differ`†]. Uniqueness from κ⁺ and condensation at ω^δ = δ hold for the J-levels in the same words [`one_measure_J`†, `condensation_J`†]. Condensation at the other
   J-levels, and fine structure, are not treated."
3. Introduction. Old: "`RoadCrossRootMainPlainMeas.lean` and `RoadCrossRootMainPlainMore.lean` import only mathlib." New: "`RoadCrossRootMainPlainMeas.lean`, `RoadCrossRootMainPlainMore.lean` and, for J-levels
   and measurable cardinals, `RoadCrossRootMainPlainJ.lean` import nothing but mathlib and each other." If this is accepted, `names.py` has to be run again with the five new names.

**ROADMAP.md, row "3. One measure", column "Has".** It says nothing on J-levels or measurable cardinals so far, so there is nothing to remove. To add after the sentence that ends with
"`lanes/main/agents-2026-12-23/plain-measure-2/NOTE.md`).":

"For levels closed under rudimentary functions: J_δ[V] = L_δ[V] for every class V if ω·δ = δ (`LevelsAgree`; not at d + ω for V = ∅, ω·d = d > 0, `levels_differ`; whether the condition is exact is open here), so
uniqueness from κ⁺ and condensation at ω^δ = δ hold for J-levels (`OneMeasureJ`, `CondensationJ`; no fine structure). An ordinal has a normal measure on all its subsets iff it is a measurable cardinal, defined from
the ultrafilters of mathlib (`MeasurableIff`; at ω there is the ultrafilter but no normal measure, `OmegaDiffers`) [Lean, not audited; `lanes/main/agents-2026-12-23/j-levels/NOTE.md`]."
