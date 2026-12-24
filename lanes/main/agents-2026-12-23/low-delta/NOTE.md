# low-delta: collapses and two critical points for lengths δ that are not ample or large

23 December 2026, Claude lane (Opus 5.6). Continues `../closed-delta/NOTE.md`. Row ONE MEASURE (a). The three main theorems hold for all limits δ: `../low-all/NOTE.md`.
Grades: [Lean] is in a library module, [hand] is argued here only, [open] is not decided. One measure in each structure; nothing on consistency strength; no claim of novelty.

**Answer to 1: ω·δ = δ is enough.** A part X of L_δ[V] with witnesses for one fixed finite list of bounded formulas collapses to a level L_d[V'], V' the image of V. κ need not be a subset of X. [Lean]
**Answer to 2: from κ⁺ on.** For κ ≤ κ', δ ≥ κ⁺ of L[V] and δ' ≥ κ'⁺ of L[V'], the second level is a stage of the iteration of the first one, up to the length. For δ' < κ⁺ of L[V] this fails, also for the best V. [Lean]

## 1. Weak or missing, first

- **One short side is only partly settled.** The failure (`short_fails`) has the second level short. If the first level is short (δ < κ⁺ of L[V]) and the second one is long, I have no example and no theorem beyond
  `subsets_compare` and `agree_club`. [open]
- **The failure depends on what "stage" means.** In `short_fails` the second level is a stage of L_d[V], the same V at a shorter length. It is not a stage of L_δ[V]. So V' does come from V, but not at the length δ. I have no
  example of two short levels on κ < κ' that are not related in this wider sense, and I did not search the `Bad` levels at κ for one. [open]
- **The bound is sharp for the pair, not for each V.** For each e < κ⁺ of L[V] some length d between e and κ⁺ fails (`exists_short`: ω·d = d), and in fact `no_stage` covers each d with ω·d = d, κ < d < κ⁺ of L[V].
  That is under the hypothesis that κ is a regular cardinal, in the universe and not only in L[V] (used once, in `exists_dom`). For countable levels nothing is said about failure.
- **κ and κ' are assumed closed** (`Closed`) in `two_plus`, `level_two_plus`, `kp_same`. This holds for uncountable cardinals; I did not derive it from normality.
- **Collapses with κ' = κ, κ not a subset of X, d < κ⁺ of L[V'].** Not settled whether V' and V agree. It is close to `agree-gap` and was left out. [open]
- **Not shown that ω·δ = δ is necessary** for the collapse. Other limits belong to `all-lengths`.
- The list of formulas in `condensation_low` exists; it is not written out as a program.
- Well-foundedness is a hypothesis in `subsets_compare`. In `level_two_plus` it is proved.
- `col_empty`, `kp_min`, `sub_stage`, `subsets_compare` are ports of the ample versions (`CoitAgreeUnique`, `CoitKapGap`, `CoitKapSmall`). `level_two_plus` uses `level_two_kappas` as it stands, on longer auxiliary levels.
- No outside source was opened for this task; only modules of this library. Not audited by another agent. Not restated from plain definitions.

## 2. Collapses [Lean]

Modules `lean/LogicUnity/CrossRepo/RoadCrossRootMainCoitLow{Full,Cond,Normal}.lean`, namespace `…MainCoitPart.Low`. `Omc δ`: 0 < δ and ω·δ = δ. `imgV V X`: the images of the elements of V ∩ X under the collapse `mos X`.

- `exists_lvF`: one bounded formula Θ(z, Y, B) for all V. If it holds, z is a level of V. If ω·δ = δ and b < δ, there are Y, B in L_δ[V] with Θ(L_b[V], Y, B). No κ and no numbers for sets.
- **`condensation_low`**: there is one finite list L of bounded formulas such that for all V, X, δ with ω·δ = δ, X ⊆ L_δ[V] and witnesses in X for the formulas of L (`Wit`): X collapses to L_d[V'], d ≤ δ, with ∈ and the
  predicate kept (`Cnd`). Nothing is assumed on V, on κ or on the ordinals in X.
- **`condensation_normal`**: V normal on κ < δ, X with witnesses for all bounded formulas (`Sub1`). Then κ ∈ X (`kap_in`), κ goes to some κ' ≤ κ, ω·d = d, κ' < d, and V' is normal on κ' in L_d[V'].
- **When is it the same V?** (`same_iff`) If all a < κ are in X: κ' = κ, V' and V agree on L_d[V'], and L_a[V'] = L_a[V] for a ≤ d. If κ' < κ: never, since κ' ∈ V' and κ' ∉ V, and κ' is in both levels.
  (`same_long`) If κ' = κ, κ is closed, d ≥ κ⁺ of L[V'] and δ ≥ κ⁺ of L[V]: the same levels and large sets, whatever ordinals X has.
- `small_part`: if κ is uncountable, each countable P ⊆ L_δ[V] is in such an X with κ' < κ.

So what is needed when κ is not a subset of X: nothing for "a level with a normal measure"; for "the same V" that κ is not moved, and κ ⊆ X or d ≥ κ⁺ of L[V'].

## 3. One measure, two lengths [Lean]

Module `…LowLen`, namespace `…MainCoitPart.Dir.Cld.Low`. V is normal on κ for δ' ≤ δ, ω·δ = δ, ω·δ' = δ'; I is a linear order with well-founded iterates (`wf_len`: well-foundedness goes from δ to δ').

- `jm_sat`: the iterate of L_δ'[V] along I goes into the iterate of L_δ[V] along I, and bounded formulas keep their truth. κ goes to κ.
- `kp_le`: κ_I(δ') ≤ κ_I(δ).
- **`kp_same`**: if κ is closed and δ' ≥ κ⁺ of L[V], then κ_I(δ') = κ_I(δ), and V_I(δ'), V_I(δ) agree on the common sets. Reason (`jm_onto`): each function κⁿ → κ of L_δ[V] is in L_{κ⁺}[V].

## 4. Two measures [Lean]

Modules `…LowTwo` (`MainCoitPart.Low`), `…LowBoth` (`MainCoitPart.Dir.Cld.Low`). ω·δ = δ, ω·δ' = δ', V normal on κ in L_δ[V], V' normal on κ' in L_δ'[V'].

- `subsets_compare`: no condition on the lengths, all iterates of length < θ well-founded, θ regular uncountable, |δ|, |δ'| < θ. One of the two levels has all subsets of min(κ, κ') of the other one.
- **`level_two_plus`**: κ ≤ κ', both closed, δ ≥ κ⁺ of L[V], δ' ≥ κ'⁺ of L[V'], θ = (2^|κ'|)⁺. Then all stages a < θ of L_δ[V] are well-founded, and for one of them κ_a = κ', V_a and V' agree on the sets that are in both
  levels, and L_e[V_a] = L_e[V'] for all e ≤ δ_a, δ'. `level_two_kappas` needed δ, δ' ≥ (2^θ)⁺ and normality at larger lengths; both are gone.
  Proof: `Bnd.normal_plus` makes V, V' normal at all lengths; `level_two_kappas` applies to longer levels; `kp_same` brings the stage back to δ.

## 5. The failure below κ⁺ [Lean]

Modules `…LowDom`, `…LowFirst`, `…LowBoth`. κ is a regular cardinal and closed; δ' < κ⁺ of L[V] ≤ δ; ω·δ = δ, ω·δ' = δ'.

- `exists_dom`: for e < κ⁺ of L[V] some g : κ → κ in L_{κ⁺}[V] is above each f : κ → κ of L_e[V] on a final segment of κ. (g(ξ) is the least bound of f_i(ξ), i < ξ, for a list (f_i) of L_e[V] in L[V].)
- **`first_lt`: κ₁(δ') < κ₁(δ)**, for the image κ₁ of κ in the first ultrapower. The class of g is above the image of κ₁(δ').
- **`no_stage`**: the first stage of L_δ'[V] is a level with a normal measure on κ₁(δ') > κ, and κ₁(δ') is not κ_a for any stage a of L_δ[V].
- `exists_short`: V has κ as its largest element and κ is closed; then the d with ω·d = d are cofinal in κ⁺ of L[V].
- **`short_fails`**: V = `fam U`, U a normal measure on all subsets of κ. All hypotheses hold, for cofinally many d < κ⁺ of L[V] and every δ ≥ κ⁺ of L[V] with ω·δ = δ. The stages exist (`wf_fam`).

With `kp_same`: κ₁(δ) is constant from κ⁺ of L[V] on, and smaller before. By `level_two_plus`, the first stage of such a short level is itself short: δ'₁ < κ₁⁺ of L[V₁], if κ₁ is closed. [hand, contraposition]

## 6. The exact steps that needed ample or large δ

| Step | Needed | Now |
|---|---|---|
| "z is a level", in the proof of condensation | δ ample: numbers for sets in truth for L_D[V] | certificates, ω·δ = δ (`exists_lvF`) |
| V normal at larger lengths, in `level_two_kappas` | a hypothesis | δ ≥ κ⁺ of L[V] (`Bnd.normal_plus`) |
| more than κ' common values of the two maps, in `level_two_kappas` | δ, δ' ≥ (2^θ)⁺ | used on auxiliary longer levels only |
| back from the longer level to δ (`jm_onto`) | – | **all functions κⁿ → κ of the longer level are in L_δ[V]: true from κ⁺ of L[V] on, false below** (`exists_dom`) |

The last line is the step that cannot be had for shorter lengths.

## 7. Checks

- Official builds: `scratch/build1.log` (first three modules), `scratch/build2.log` (all eight; 3845 jobs, EXIT 0).
- Axioms: `scratch/AxL.lean`, `scratch/AxL.log`: 96 declarations, only propext, Classical.choice, Quot.sound; one uses none. No `sorry`, no `native_decide`.
- Kernel replay with leanchecker, all eight modules in three runs, each exit 0: `scratch/replay.log`.
- Commits: `37ef005` (Full, Cond, Normal), `c132d8f` (Two, Dom, First, Len, Both).

## 8. Suggested text for ROADMAP.md, row ONE MEASURE (a)

To "Proved": "Collapses and two critical points without large δ [Lean]: if ω·δ = δ, each X ⊆ L_δ[V] with witnesses for one fixed finite list of bounded formulas collapses to a level L_d[V'] (`condensation_low`), with a normal
measure on κ' ≤ κ also if κ is not a subset of X (`condensation_normal`); it is the same V if κ ⊆ X and never if κ' < κ. For κ ≤ κ' closed, δ ≥ κ⁺ of L[V], δ' ≥ κ'⁺ of L[V'], L_δ'[V'] is a stage of the iteration of
L_δ[V] up to the length (`level_two_plus`). For δ' < κ⁺ of L[V] this fails, already for a normal measure on all subsets of κ (`short_fails`)."

In "Missing", in place of condensation and two different κ for δ that are not ample or large: "a short first level against a long second one; two short levels on κ < κ' that are not stages of the same V at some lengths;
agreement of V and V' for a collapse with κ' = κ, κ not a subset of X, d < κ⁺ of L[V']."
