# A measure at length μ that disagrees with U, if μ has cofinality ω (`agree-gap`)

23 December. U is a normal measure on all subsets of κ, V = `fam U` is U as a family of sets, M = L[V], μ = `plus V κ` is the κ⁺ of L[V] (`plusL V κ` in the plain statements).
Modules `RoadCrossRootMainCoitGapCalc`, `Rnk`, `Hul`, `Tree`, `Dis`, `Col`, `Main`, `Len`, `Plain` (the plain statements). No other module and no page was changed.

## Weak or missing
1. **Only cofinality ω.** For μ < κ⁺ of uncountable cofinality there is neither a proof nor a counterexample; see "Question". If μ = κ⁺, no small level has length ≥ μ, by its size (checked in `scratch/Ax.lean`).
2. The theorem has "μ has cofinality ω" as a hypothesis. **No example of a V with this property is given**, and nothing is said on when it holds.
3. One level L_μ[W] is given, not many; how many such W there are at length μ is not examined. Nothing is said on lengths d with μ < d < κ⁺ of L[W].
4. The step from a longer level to the exact length needed a new lemma on iterates (`wf_cut`). The proof before it gives only a length d ≥ μ (`gap_cof`).
5. The Lean proof is not the sketch of `agree-bound`: it does not use the ultrapower N. So the sketch itself is checked by hand only.
6. Not read by a second person.

## Proved in Lean
- `disagree_at_plus`: **NormalAll V κ and cof(plusL V κ) = ℵ₀. Then there are V' and y with Differ κ V' (plusL V κ) y V, and plusL V κ < plusL V' κ.**
  `Differ κ V' μ y V` says: κ < μ, |μ| ≤ |κ|, ω^μ = μ, V' is a normal measure on κ for the sets and functions in L_μ[V'], its iterates along well-orders are well-founded, y is in L_μ[V'] and in L_μ[V], y ∈ V' and y ∉ V.
  So in `agree_exact` the condition "κ⁺ of L[V'] is at most d" cannot be left out in this case, not even for V' with well-founded iterates (`scratch/Ax.lean`).
- `two_at_plus`: L_μ[V] is a small level too; so two small levels of length exactly μ disagree. Same hypotheses.
- `cut_exact` (no condition on the cofinality): if a small level L_d[W] of some length d ≥ μ disagrees with V, then L_μ[W] is a small level and disagrees with V. **So the open question is only about the length μ.**
- `wf_cut`: κ < D, D ample, W normal on κ at length D, the iterates of L_D[W] along well-orders well-founded. Then for each d ≤ D those of L_d[W] are well-founded too. L_d[W] need not be an elementary part of L_D[W].
- `long_plus`, `plusL_eps`: μ is a limit of the ordinals in `fixC κ`; so ω^μ = μ.
- `gap_two` (inner form): two small levels at κ of lengths ≥ μ that disagree with each other, from a sequence e_k < μ, k < ω, cofinal in μ.

## Proof
m is a long ordinal above μ. A **node** at ξ < κ is a p ∈ L_m[V] such that the elements of L_m[V] that are definable from κ, p and the elements of rank < ξ have no ordinal in [ξ, κ). Let H(ξ, p) be this set.
- **Ranks** (`exists_rnk`, `ev_hr`). For nodes p, p' at ξ and R ∈ L_m[V] write p →_R p' if p ∈ H(ξ, p') and some R' ∈ H(ξ, p') has the same pairs of ordinals < ξ as R. This is definable in L[V]; so L[V] has the ranks "for some R all p' with p →_R p' have smaller rank". A node without a rank is **good**. A good p has for each R a good p' with p →_R p' (`good_step`).
- **Each p is good at almost all ξ** (`good_ae`). If not, p has a rank with a set R_ξ at almost all ξ. The R_ξ, chosen in L[V], are the parts below ξ of one R ⊆ κ × κ, by normality; the pair of p and R is a node with a smaller rank at almost all ξ; and so on.
- **Two good nodes disagree** (`split_ae`): at almost all ξ there are good p, p', and A ∈ H(ξ, p), A' ∈ H(ξ, p') with A ∩ ξ = A' ∩ ξ, A ∈ V, A' ∉ V. If not, let S = {ξ : S ∩ ξ is not of the form A ∩ ξ with p good, A ∈ V ∩ H(ξ, p)}. Then S ∈ L[V], and S ∈ V iff S ∉ V.
- **Small levels at ξ** (`small_of`). Let R_k ∈ L[V] be well-founded of length e_k. From a good p take p = p₀ →_{R₀} p₁ →_{R₁} … . The union of the H(ξ, p_k) has no ordinal in [ξ, κ) and contains ordinals in the order of each R_k ∩ ξ². Collapse a part of size |ξ|. The iterates are well-founded, since everything is a part of the one level L_m[V] (point (v) below).
- **Limit** (`exists_lim'`, `lim_len`). The limits at κ of these levels have ordinals in the order of each R_k, so length ≥ e_k for each k, so ≥ μ. The two limits disagree on the limit of the sets A ∩ ξ. If both agreed with V up to μ, they would agree with V everywhere (`agree_up`).
- **Length μ**: `wf_cut` and `agree_iff`.

## The sketch, read again before any Lean [hand]
N = Ult(M, V∩M), i : M → N, κ₁ = i(κ), U₁ = i(V∩M). This part was written first; the Lean proof below does not use N.

| Step | Verdict |
| --- | --- |
| (i) i''Z is in N and survives each step of the derivation | **Holds.** Z ∈ M has size κ there; h : κ → Z onto in M gives i''Z = i(h)''κ ∈ N. i''Z ≺ L_{i(μ)}[U₁] (Tarski–Vaught) and i''Z ∩ κ₁ = κ. For e < μ take Z' ≺ L_μ[V] in M of size κ with Z ∪ e ⊆ Z'; the order type of i''Z' is that of Z', so ≥ e. So by induction on η all i''Z are in P_η. The induction is carried out in M; the family {i''Z} is in M and need not be in N. This is why the derivation (or a rank) is needed: one cannot take this family itself as a closed set in N. |
| (ii) the derivation is computed in N and its last set G is not empty | **Holds.** P₀ and the step are defined in N; the sequence decreases and stops at a closed G; G contains all i''Z by (i). |
| (iii) if all W agreed, their union would be V∩M, so in N | **Holds.** For Z transitive the collapse of i''Z is L_e[V] with V. If all members of G gave levels that agree on common sets, the union of the W over G would be V∩M, and it is in N. But no ultrapower by a measure contains this measure. |
| (iv) X_{k+1} adds no ordinal below one of X_k | **Holds** in L_{i(μ)}[U₁], because there each γ has size ≤ κ₁: X ∩ γ = g_γ''κ with the least g_γ from κ₁ onto γ. **But it is not needed**: the disagreement is about subsets of κ, and A ∩ κ for A ∈ X does not change when X grows. The Lean proof does not use it, and so may take the parts X in a level much longer than μ. |
| (v) the union has well-founded iterates at length μ | **Holds**, but only because all X_k are parts of one level: the union X is elementary in it, so its collapse maps into it, and well-foundedness goes down along this map. That each X_k alone gives a level with well-founded iterates would **not** be enough: the functions of a descending sequence can come from infinitely many of the X_k. |

No step fails.

## Question (uncountable cofinality)
V is a normal measure on all subsets of κ, and μ = κ⁺ of L[V] is less than κ⁺ and has cofinality λ > ω. Is there a V', normal on κ at length μ with well-founded iterates, that disagrees with V on a set in L_μ[V] ∩ L_μ[V']?
- By `cut_exact` a length d ≥ μ would be enough.
- Below μ there is no obstacle: such V' exist at lengths above each e < μ (`disagree_below`).
- **Where the construction stops.** One needs, at almost all ξ, a chain of good nodes with R_α at step α, for the α < λ (or α < ξ, if λ = κ). At step ω the union of the H(ξ, p_k) is still elementary, without ordinals in [ξ, κ), and gives a small level. To go on one needs one good node p_ω with all p_k in H(ξ, p_ω). The sequence of the p_k is chosen outside L[V] and need not be in L_m[V]; and "good" only says that each single step can be made. So no p_ω is given. In the sketch the same happens: the union of X₀ ⊆ X₁ ⊆ … need not be in N, so it need not be in G.
- What would be enough: a definable class of nodes with the step property that also has upper bounds for all chains of length < λ that are chosen in this way. I do not know one.

## Text for ROADMAP.md (suggestion)
- old: Open: whether some W with well-founded iterates and μ ≤ d < κ⁺ of L[W] disagrees with U; by hand, yes if μ has cofinality ω.
- new: **If μ has cofinality ω, there is a W, normal on κ at length exactly μ with well-founded iterates, that disagrees with U on a set in L_μ[U] and L_μ[W]** (`disagree_at_plus`), so the condition in `agree_exact` is needed there. For any μ, a disagreement at some length d ≥ μ gives one at length μ (`cut_exact`) [Lean, not audited; `lanes/main/agents-2026-12-23/agree-gap/NOTE.md`]. Open: μ < κ⁺ of uncountable cofinality.

## Checks
- Official build of `CoitGapPlain` through `tools/build.sh`: 3827 jobs, exit 0 (`scratch/build.log`). No `sorry`, no `native_decide`.
- Axioms of 25 theorems: propext, Classical.choice, Quot.sound (`scratch/Ax.lean`, `Ax.log`).
- leanchecker on the nine modules through `tools/bigrun.sh`: exit 0 for all (`scratch/kernel.log`).
- `scratch/CoitGap*.lean` are the same files with short import names.
