# Two structures with one measure: agreement of stages, and one measure for one κ

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-stage-agree`. It continues `../level-stages/NOTE.md`. New files only; no other module and not ROADMAP.md was changed.

**Status.** `NormalAt V κ δ`: V is a normal measure on κ for the sets and functions in L_δ[V]; δ is ample, κ < δ. All three points of the task are proved in Lean:

1. For two structures there is a club of λ < θ with κ_λ = λ = κ'_λ, and there V_λ and V'_λ agree on the common sets. The cofinality of λ is not used.
2. V_a ∉ N_b for a < b. V_a ∈ N_a holds for all a if cof δ > 2^κ.
3. If δ, δ' ≥ (2^θ)⁺ with θ = (2^κ)⁺ and the iterates of length < θ are well-founded, then V and V' agree on L_δ[V], and L_d[V] = L_d[V'] for d ≤ δ, δ'. For two normal measures W, W' on all subsets of κ: L_d[W] = L_d[W'] for every ordinal d, and W and W' agree there.

Modules, prefix `RoadCrossRootMainCoitAgree`: `Tail`, `Diag`, `Collapse`, `Fix`, `Unique`, `Normal`; names in `LogicUnity.CrossRepo.MainCoitPart.Stg`. Builds: `scratch/build-summary.log` (last build 3731 jobs, exit 0). Audit: `scratch/ax.py`, `scratch/axiom-summary.log`: 115 declarations, at most `propext`, `Classical.choice`, `Quot.sound`. Kernel replay: `scratch/replay.log`, exit 0 for all six modules.

## 1. Wrong, empty or missing, first

- **Correction to `../level-stages/NOTE.md`, section 6.** I wrote there that uniqueness for an ample δ should need fine structure. For large δ it does not: `measure_unique`. For small δ (below the bound in section 4) the question is still open here. I have neither a proof nor a counterexample.
- **`measure_unique` does not apply to the structures of `exists_level_card`.** Those have δ < κ⁺, and the theorem needs δ > (2^κ)⁺. Its hypotheses are met by normal measures on all subsets of κ (`one_measure`, from `normalAt_ofZ`). I have no weaker example.
- **Jech's Theorem 19.14(ii) is not proved in full.** It asks for D ∈ L[D] with "D is a normal measure on κ" true in L[D] only. Here well-foundedness of the iterates is a hypothesis (`measure_unique`), or it comes from countable completeness for all subsets (`one_measure`). The step "the iterates of a level L_δ[D] are well-founded if D is a measure in L[D] only" is missing. There is also no class L[D] here, only all levels L_d[D].
- **Point 1 says nothing about sets in only one of the two stages.** V_λ and V'_λ agree on Lev ∩ Lev'. By `levels_at` the shorter of the two levels is an initial part of the longer one, so for equal lengths the stages are equal.
- **λ of cofinality ω with κ_λ = λ = κ'_λ, but not a limit of common fixed points, is not covered.** The two sequences of critical points could have disjoint tails. Not decided.
- **That V_a ∈ N_a can fail is not proved.** `pred_in` only gives a sufficient condition.
- **For δ ≤ θ I cannot verify the hypothesis of `unique_of_common`.** My supply of common images is common fixed ordinals above κ, and there are none in this case: j(a) ≥ j(κ) = θ ≥ δ > a for κ ≤ a < δ [hand].

## 2. Point 1 [Lean, `Tail`]

W is a well-order, all stages N_a, a ∈ W, are well-founded.

**`tail_iff`.** b ∈ W is a limit, y ∈ N_b, y ⊆ κ_b. There is a < b such that for all d with a ≤ d < b: y ∈ V_b iff κ_d ∈ y. *Proof:* y = π_{ab}(x) for some a < b. For d in [a, b): κ_d ∈ π_{db}(π_{ad}(x)) iff π_{ad}(x) ∈ V_d (`pred_iff`), iff x ∈ V_a, iff y ∈ V_b. So the tails of the critical points generate V_b at each limit b, also for cof b = ω. (This is Jech, Lemma 19.10.)

**The λ** (`agr`): 0 < λ < θ, and below λ the ordinals μ with κ_μ = μ = κ'_μ are unbounded. Then κ_λ = λ = κ'_λ by continuity. If y is in both stages, the two tails have a common point μ, and y ∈ V_λ iff μ ∈ y iff y ∈ V'_λ (`agree_at`).

**`agree_club`.** θ regular and uncountable, |δ|, |δ'| < θ, all stages below θ well-founded: these λ form a club in θ (`ClubIn θ`). *Proof:* κ_a < θ for a < θ (`kap_theta`), since κ_θ = θ and the stages at order-isomorphic indices are equal (`stage_iso_eq`; an isomorphism of two levels is the identity, `iso_id`). Then close off under a ↦ κ_a, κ'_a in ω steps.

**Is uncountable cofinality needed?** No. `agr_of_cof`: a λ < θ of uncountable cofinality with κ_a, κ'_a < λ for all a < λ is one of these λ. The club also contains λ of cofinality ω. What is used is that common fixed points are unbounded below λ.

Also here: `wf_theta`, M_θ is well-founded if all M_a, a < θ, are (θ regular, uncountable).

## 3. Point 2 [Lean, `Diag`]

**`diag`.** For f ∈ L_δ[V] it is impossible that for all y ⊆ κ in L_δ[V]: y ∈ V iff {x < κ : y ∩ x ∈ f(x)} ∈ V. *Proof:* there is y ∈ L_δ[V] with x ∈ y iff y ∩ x ∉ f(x), for all x < κ. The recursion for y is done inside one level B that contains all elements of all values f(x): x ∈ y iff no z ∈ B is a correct attempt below x with z ∈ f(x) (`diag_core`). A set y ∩ x outside B is not in f(x), so nothing is lost. For this y the two sides are complementary.

**`next_notin`.** For s = a+1 no u ∈ N_s has the same subsets of κ_a (from N_a) as V_a: u is the value at κ_a of some f ∈ N_a, y = π(y) ∩ κ_a, and Łoś's theorem gives the statement refuted by `diag`, for the structure N_a.

**`pred_notin`.** a < b: there is no u ∈ N_b with the elements of V_a. *Proof:* `low_on`: for Q ∈ N_s and u ∈ N_b the set {q ∈ Q : π_{sb}(q) ∈ u} is given by an element of N_s. Each u ∈ N_b is a part of the image of some constant set (`cst_cover`). Subsets of κ_a do not move from s to b. So V_a would be given in N_{a+1}, against `next_notin`.

**V_a ∈ N_a.** `pred_in`: if cof δ > 2^κ then V ∩ L_δ[V] ∈ L_δ[V] (all subsets of κ in L_δ[V] are in one L_d[V], d < δ). `pred_in_stage`: if V ∩ L_δ[V] ∈ L_δ[V] then V' ∈ L_δ'[V'] for each stage.

## 4. Point 3: one measure for one κ [Lean, `Collapse`, `Fix`, `Unique`, `Normal`]

κ is the same in both structures. θ is regular, uncountable, 2^κ < θ. j : δ → Ord and j' : δ' → Ord are the maps of the ordinals into the iterates of length θ. Both iterates carry the hierarchy over the club filter on θ, both maps preserve bounded formulas (`jo_into`), do not move ordinals below κ (`jo_low`), and take κ to θ (`jo_kappa`).

**`two_maps`** (no size condition). Let η be the order type of {a < δ : j(a) ∈ ran j'}. For o < η the o-th sets of the two hierarchies are equal, and one is in V iff the other is in V'. *Proof:* the set {a : j(a) ∈ ran j'} contains the least witnesses of bounded formulas, because they are the same on both sides (`cmn_sk`). So it satisfies the rule of the hierarchy and collapses to an initial part of it (`collapse`). The collapse does not change parts below κ, and V, V' depend only on these.

**`small_number`.** Each set of the hierarchy has the same part below κ as the o-th set for some o < κ⁺. (Collapse of a closed part of size κ, by Löwenheim–Skolem from mathlib.)

**`unique_of_common`.** Both iterates of length θ are well-founded, and j(a) ∈ ran j' for more than κ many a < δ. Then (`Same`): the two structures have the same subsets of κ; V and V' agree on L_δ[V]; L_d[V] = L_d[V'] for all d ≤ δ, δ'.

**`measure_unique`: the exact condition.** δ₀ is a regular cardinal, θ < δ₀ ≤ δ, δ', and μ^κ < δ₀ for all cardinals μ < δ₀; iterates of length < θ are well-founded. Then `Same`. *Proof:* below j(a) there are at most |a|^κ · θ elements (`jc_count`), so j maps δ₀ into δ₀ (`jp_small`). If j maps λ into λ and each family of κ ordinals below λ is bounded below λ, then j(λ) = λ (`jp_fix`). Closing off κ⁺ times gives such λ for both maps, unboundedly many below δ₀ (`long_close`, `common_fixed`).

**`measure_unique_explicit`.** θ = (2^κ)⁺ and δ, δ' ≥ (2^θ)⁺ are enough.

**`one_measure`.** Ω a well-order of type κ, W and W' normal measures on Ω (countably complete ultrafilters on all subsets, normal). For every ordinal d: L_d[W] = L_d[W'], and W, W' agree on the subsets of κ in L_d[W]. (Take δ = δ' a large cardinal above d.)

**Comparison with the source.** Jech, *Set Theory* (third edition), Theorem 19.14(ii), p. 348: for every κ at most one D ⊆ P(κ) with D ∈ L[D] and L[D] ⊨ "D is a normal measure on κ". His proof (Lemmas 19.15–19.18, pp. 348–350):

- λ regular > κ⁺: both λ-th iterates are L[F], F the club filter on λ (19.17).
- A is a set of κ⁺ ordinals above λ that both embeddings do not move, θ a cardinal above A that both do not move (19.15(ii): cf λ > κ and γ^κ < λ for γ < λ give i(λ) = λ).
- Each X ⊆ κ in L[D₁] is a Skolem term in L_θ[D₁] of ordinals below κ, elements of A, and D₁ (19.16). The same term in L_θ[D₂] gives Y. The two images are the same set, so X = Y, and X ∈ D₁ iff Y ∈ D₂.

The condition on δ is my own: Jech has a class, and I did not find a version for levels in what I read. The count and the fixed ordinals are his Lemma 19.15. In place of Skolem terms I use the collapse of the set of common images, so no fixed θ above A and no full elementarity of j is needed, only bounded formulas.

## 5. Sources

- Read (text of the cited lemmas with proofs): Jech, *Set Theory*, chapter 19, a copy on a TU Delft course page (through web.archive.org): pp. 339, 344, 348–350.
- Read in part: Steel, *An Introduction to Iterated Ultrapowers* (lecture notes 2015): Lemma 3.1 (a measure is not in its own ultrapower, by i_U(κ) < i_W(κ); a different proof from `diag`), Lemma 3.6 (comparison). Steel, *An Outline of Inner Model Theory*, section 3. Lücke–Schlicht, arXiv 1704.00511, section 3.
- Statements only: Steel, comparison lemma paper (Theorems 1.3, 1.6, 1.7); Rodríguez–Trang, *L(R,μ) is unique*, introduction.
- Not read: Kunen 1970, Kanamori, Gaifman, Dodd–Jensen. The recursion in `diag` is my own argument; I did not look for it in the literature.

## 6. Not checked

- Whether the bound (2^θ)⁺ can be lowered, and what holds for κ⁺ ≤ δ < (2^κ)⁺.
- Different κ, κ' (Jech 19.14(iii)): not touched.
- Whether ample is needed in `Collapse` and `Fix`. `two_maps`, `small_number`, `jp_fix`, `jp_small` do not use it; `Unique` uses it to pass between sets and numbers.
