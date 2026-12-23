# Two structures with one measure on κ ≤ κ', and well-founded iterates for a measure that is normal only inside

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-two-kappas`. It continues `../stage-agree/NOTE.md`. New files only; no other module and not ROADMAP.md was changed.

**Status.** `NormalAt V κ δ`: V is a normal measure on κ for the sets and functions in L_δ[V]; δ is ample, κ < δ. Proved in Lean:

1. **Point 1.** If V is normal for the sets and functions in L_μ[V], μ ≥ δ a regular cardinal, then all iterates of (L_δ[V], ∈, V) along well-orders are well-founded (`wf_level`). Nothing is assumed of other subsets of κ. If V and V' are normal measures on κ for all levels L_δ[V], L_δ[V'], then L_d[V] = L_d[V'] for every ordinal d, and V, V' have the same elements in it (`inner_one_measure`).
2. **Point 2.** For κ ≤ κ' and large δ, δ' the second structure is a stage of the iteration of the first one, on the common part of the levels (`two_kappas_explicit`, `level_two_kappas`).
3. **Point 3, in part.** For all ample δ, δ' one of the two structures has all subsets of min(κ, κ') of the other one (`subsets_compare`). Uniqueness of V for δ < κ⁺ is not decided.

Modules, prefix `RoadCrossRootMainCoitKap`: `Mark`, `Gap`, `Stage` (point 2); `Rec`, `Chain`, `Tree`, `Name`, `Inner`, `Well`, `Level` (point 1); `Small` (point 3). Names in `LogicUnity.CrossRepo.MainCoitPart.Stg`. Builds: `scratch/build-summary.log`. Audit: `scratch/ax.py`, `scratch/axiom-summary.log`: 129 declarations, 20 without axioms, the others at most `propext`, `Classical.choice`, `Quot.sound`. Kernel replay: `scratch/replay*.log`.

## 1. Wrong, empty or missing, first

- **No counterexample for δ < κ⁺, and no proof of uniqueness.** The method cannot reach it: `unique_of_common` asks for more than κ ordinals a < δ with j(a) ∈ ran j', and there are only |δ| ≤ κ ordinals below δ. The larger set of common images is what makes the collapse long enough to contain every subset of κ. The open case is only for predicates that are normal at small δ and not at large levels: if both are normal at large regular levels, `inner_unique` gives equality at all smaller d.
- **`subsets_compare` says nothing on V and V'.** The two images of a set y ⊆ κ in the common iterate can differ, as far as I know. Its hypothesis is that the iterates are well-founded.
- **Point 2 does not say that the lengths are equal.** The stage has length δ_a ≥ δ, the second structure has length δ'. "Same" means: the same subsets of κ', the same large sets, and L_d[V_a] = L_d[V'] for d ≤ δ_a, δ'.
- **That normality for L_δ[V] alone, δ not a regular cardinal, is not enough for well-foundedness is not shown.** I have only that the next regular cardinal ≥ δ is enough. Regularity is used three times (section 3). A weaker closure of the outer level should do [conj].
- **No class L[V].** "For all levels" stands for "true in L[V]". The step between the two is by hand: each subset of κ and each function κ → κ in L[V] is in some level.
- **No example is given of a V that is normal at all levels L_δ[V] and is not of the form U ∩ L_δ[V] for a normal measure U on all subsets of κ.** The examples known here come from normal measures on all subsets (`normalAt_ofZ`).
- **Correction to `../stage-agree/NOTE.md`, section 1:** the item that Jech's Theorem 19.14(ii) is not proved in full, because the well-foundedness for a measure in L[D] only is missing, is now settled for levels by `wf_level` and `inner_one_measure`.

## 2. Point 2: κ < κ' [Lean, `Mark`, `Gap`, `Stage`]

**Source.** Jech, *Set Theory*, 3rd edition: Theorem 19.14(iii), proof on p. 351; Lemma 19.19 and its proof, pp. 350–351 (read in a copy on a course page). The proof of (iii) takes the α with i_{0,α}(κ₁) ≤ κ₂ < i_{0,α+1}(κ₁), excludes "<" by Lemma 19.19 and then uses uniqueness for one κ. I follow this. The proof of the lemma below is different: Jech writes γ as a term in κ and ordinals that are fixed by both embeddings. Here the common images of `stage-agree` take the place of these ordinals.

**Statement** (`two_kappas`). (L_δ[V], ∈, V), (L_δ'[V'], ∈, V') with ample lengths and one normal measure on κ ≤ κ'. θ is regular and uncountable, 2^κ' < θ, all iterates of length < θ are well-founded. δ₀ is regular, θ < δ₀ ≤ δ, δ', and μ^κ' < δ₀ for all μ < δ₀. Then there is a < θ with κ_a = κ', and N_a and the second structure are the same (`Same`). Explicit: θ = (2^κ')⁺ and δ, δ' ≥ (2^θ)⁺. `two_measures`: two normal measures on all subsets.

**`mark`.** a ⋖ s ≤ b, κ_a < γ < κ_s. There is y ⊆ κ_a in N_a such that γ is the least element above κ_a of π_{ab}(y). *Proof:* γ is the value at κ_a of some f ∈ N_a. Let y be the set of the f(x) < κ_a with x < f(x) and f(x') < x for all x' < x with f(x') < κ_a. For such x, f(x) is the least element of y above x. This bounded statement holds in N_s at κ_a.

**`no_gap`** (Lemma 19.19 for levels). κ < κ' < κ₁ is impossible. *Proof:* take y from `mark` for γ = κ', and M_θ, M'_θ the iterates of length θ. By the collapse of the common images there is z with y = T_z ∩ κ and j(z) = j'(z') for some z' (`common_num`). So the image of y in M_θ is also the image of a set y' in M'_θ (`cst_low`). In M'_θ, κ' is the generator of index 0. The shift of the indices i ↦ i+1 keeps all bounded formulas and all constants, so also κ and the image of y'. It moves the generator of index 0. So the least element above κ of this image would have two values.

**Main step.** Let s be the least index with κ' < κ_s. s is not 0 and not a limit, so a ⋖ s and κ_a ≤ κ' < κ_s. The iterates of N_a are iterates of the first structure (`stage_add`, here with equal lengths, critical points and predicates: `add_eq`). `no_gap` for N_a excludes κ_a < κ'. For κ_a = κ' apply `unique_of_common` to N_a and the second structure.

## 3. Point 1: well-foundedness [Lean, `Rec` to `Level`]

**Where the usual argument uses what.** The definition of the iterates and Łoś's theorem need only that {s : {x : R(s, x)} ∈ V} is in L_δ[V] for R in L_δ[V]. That follows from the predicate V in the hierarchy, and it was already used with δ alone. Well-foundedness needs more. A descending sequence f₀, f₁, … in the iterate gives countably many large sets, and the usual proof takes a common point. The sequence comes from outside. Each set is in V, but the sequence need not be in L_δ[V], and then the intersection can be empty (for example if κ has cofinality ω outside). So the sequence must be replaced by one inside. For this L_μ[V] must see that a relation is not well-founded.

**`rec_mem`** (bounded recursion). μ is a regular cardinal, P ∈ L_μ[V], B ∈ L_μ[V], ξ < μ, and Q(P, g, η, z) is a bounded formula that uses only the pairs of g with first entry < η. Then the solution g ⊆ ξ × B of (η, z) ∈ g iff Q(P, g, η, z) is in L_μ[V].

**`inner_chain`** (absoluteness). μ is regular and uncountable, E ∈ L_μ[V]. If E is not well-founded, then L_μ[V] has a descending ω-sequence for E. *Proof:* the ranks up to a bound < μ by recursion; the part without a rank is a non-empty set in L_μ[V] without minimal elements; then a recursion of length ω with the canonical enumeration of a level.

**Names with trees** (`St`, `Des`, `bd_e`). A name is a triple (x, e, Z): e is a finite set of indices, Z is a tree of functions from initial parts of e to κ, with a large set of successors at each node, x gives the value at each full node. One bounded formula defines "(x', e', Z') is below (x, e, Z)" for all sizes of e. `exists_tree`: each relation in L_μ[V] that is large in the product has such a tree in L_μ[V].

**`no_inner_chain`.** A sequence of such names in L_μ[V] is not descending. *Proof:* by recursion inside, s(j) is the first ξ that is a successor in all trees with j ∈ e_n. It exists, because V is countably complete for sequences in L_μ[V] (`IsMeasure.complete`; ω < κ is `omega_lt_kap`). The values at s are a descending sequence of sets.

**`wf_inner`, `wf_level`.** A descending sequence in the iterate gives a descending sequence of names with trees. They are in one level below μ, so `inner_chain` applies to the relation on this level. **How large must the outer level be:** any regular cardinal μ ≥ δ is enough. Regularity is used for (a) the countable outer sequence is in one level, (b) the ranks and the recursions stay below μ, (c) the κ many large sets of a tree are in one level.

**Results.** `inner_unique`, `inner_two_kappas`, `level_two_kappas`: the theorems on two structures without a hypothesis on the iterates. `inner_one_measure`: Jech, Theorem 19.14(ii) (p. 348), for levels, for V and V' that are normal at all levels.

## 4. Point 3 [Lean, `Small`]

**`subsets_compare`.** For a club of a < θ one of the levels N_a, N'_a is an initial part of the other one (`agree_club`), and N_a has the same subsets of κ as L_δ[V] (`sub_stage`). There is no hypothesis on the size of δ, δ'.

## 5. Sources and what was not checked

Read by me: Jech, *Set Theory*, 3rd edition, chapter 19, pp. 339, 344, 348–353 in part (Lemma 19.10, Theorem 19.14, Lemmas 19.19–19.21, Corollary 19.22). Not read: Kunen 1970, Gaifman, Kanamori, Dodd–Jensen. That `rec_mem`, the trees or `mark` are new is not claimed; I made them for this proof and did not search for them.

Possible next targets: (a) δ < κ⁺: whether V ∩ L_δ[V] is determined by κ, δ and well-foundedness; I expect that fine structure is the usual tool [conj], not read. (b) The iteration of L_δ[V] with κ' > κ in the other direction: which κ' occur, that is, the class of critical points as a definable class. (c) Subsets of κ in L_δ[V] for δ ≥ κ⁺: a count (GCH below and at κ) for levels.
