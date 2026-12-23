# Normal measures of L_δ[V] in terms of the levels, and the iterate of the whole structure

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-inner-measure-2`. It continues `../inner-measure/NOTE.md`. No module of another lane and not ROADMAP.md was changed.

**Status.** δ is ample, κ < δ, and V is a family of subsets of κ that is a normal measure on κ for the sets and functions in L_δ[V]. The definition uses only the levels. Then the iterate of the structure (L_δ[V], ∈, V) along a large regular θ is isomorphic to (L_E[C_θ], ∈, C_θ), if it is well-founded. C_θ is the club filter on θ, E is ample and δ ≤ E. So two such structures have iterates one of which is an initial part of the other. No numbers and no hierarchy T occur in these statements.

Modules, all with the prefix `RoadCrossRootMainCoitLit`: `Lev`, `Tup`, `Normal`, `Club`, `Uni`, `Los`, `Long`, `Good`, `Bin`, `Kap`, `Graph`, `Fun`, `Set`, `Wf`. Builds: `scratch/build-summary.log`. Audit: `scratch/AxL.lean`, 267 declarations, at most `propext`, `Classical.choice`, `Quot.sound`. Kernel replay of all 14 modules: exit 0 (`scratch/replay.log`).

## 1. Wrong, empty or missing, first

- **The iteration step by step** is not in the modules of this note. Here the iterate along I is defined at once, by functions of finitely many coordinates in I. That this is the usual iteration is proved in `../successor-step/NOTE.md` (section 4).
- **The predicate needed a correction on the way.** The earlier notes count a set of ordinals as large if its part below κ is in U. In the iterate this gives a class larger than C_θ. For V itself one needs that the image of κ is θ (`jc_kappa`) and that inclusion passes to the iterate (`sub_iter`). Then V becomes the family of the subsets of θ that contain a club (`den_pred`).
- **`NormalAt` is weak for δ ≤ κ.** L_δ[V] then has no function on κ, and the final segments of any limit κ satisfy the condition (`normalAt_tails`, audit 24). All theorems here have κ < δ.
- **No example without a large cardinal** is given. The examples come from a normal measure on all subsets of some well-order.
- **Well-foundedness stays a hypothesis.** It is reduced to countable orders (section 5).
- An earlier header announced `NormalAt.complete` before it was proved. Audit 24 found this and wrote the proof; it is now in `Club`.

## 2. Normal measure, in terms of the levels [Lean, `Lev`, `Tup`, `Normal`, `Club`]

`NormalAt V κ δ`:

| Field | Statement |
|---|---|
| `sub`, `empty` | V is a family of subsets of κ, ∅ ∉ V |
| `inter` | x, y ∈ L_δ[V] ∩ V implies x ∩ y ∈ V |
| `ultra` | x ⊆ κ in L_δ[V] implies x ∈ V or κ \ x ∈ V |
| `tail` | {x < κ : a < x} ∈ V for each a < κ |
| `normal` | if f: κ → κ is in L_δ[V] and {x : f(x) < x} ∈ V, then f is constant on a set in V |

- **`normalAt_iff`:** for ample δ this holds iff the condition `IsMeasure` of the earlier note holds.
- `numF_lev`, `numR_lev`: for ample δ, a function κⁿ → δ or a relation on κ has a number below δ iff its graph is an element of L_δ[V].
- `lev_low`: counting "part below κ in V" instead of V gives the same levels, at every ordinal. (Audit 23 proved this independently.)
- `NormalAt.complete` (proof of audit 24): V is κ-complete for sequences in L_δ[V]. `Club` also has the examples of audit 24: `normalAt_ofZ`, `not_omega`, `club_measure`, `club_normal`, `club_iterate`.

## 3. The iterate of an ample δ is ample [Lean, `Uni`, `Los`, `Long`]

- **`move`:** a relation that is given by one formula, the same for all levels, holds for places in the iterate iff it holds almost everywhere for the values.
- **`iter_ample`:** the length of the iterate is ample. The reason: the least increasing sequence that shows ampleness above D is coded by one ordinal below δ (`exists_steps`), and "m codes such a sequence" is given by one formula.
- **`iter_sets`:** the sets of ordinals of the iterate are the sets of ordinals of L_E[C_θ] for E the whole length. The condition on the length in `inner_sets` is gone.

## 4. The iterate of the whole structure [Lean, `Good`, `Bin`, `Kap`, `Graph`, `Fun`, `Set`]

**Definition.** I is a linear order. Take the functions (I → κ) → L_δ[V] of the form s ↦ f(s(i₁), …, s(iₙ)), where the graph of f: κⁿ → L_δ[V] is an element of L_δ[V]. Identify functions that are equal almost everywhere, for the product of V along I. Membership and the predicate V are taken almost everywhere (`SName`, `SIter`). By `srel_tame` each set on which such a relation holds is the pull-back of a set in L_δ[V], so it or its complement is large.

**`set_iterate`.** Let δ be ample, `NormalAt V κ δ`, θ regular, uncountable and larger than the number of functions κⁿ → κ. Let the iterate along θ be well-founded. Then there are an ample E ≥ δ and an isomorphism of the iterate with (L_E[C_θ], ∈, C_θ).

**`set_initial`.** Two such structures (δ, κ, V), (δ', κ', V') and one θ as above for both: one iterate is isomorphic to an initial part of the other, with membership and the predicate. The initial part is closed under elements.

*Method.* Each element of L_δ[V] has a name, an ordinal below δ. Truth about names is given by one formula for all levels (`Ready`, `uni_tr`), so it passes to the iterate (`bin_iter`, `big_iter`). The function from names to sets is an element of L_δ[V] (`nam_graph`). So functions to sets and functions to names are the same up to this map (`sfun_of_num`, `num_of_sfun`). That the set of a function does not depend on the names is an induction on ∈ (`den_unique`).

**The two points of audit 23.**

1. *Functions of the level against functions with a number:* settled. The iterate is built from all functions κⁿ → L_δ[V] in L_δ[V].
2. *The length of the iterate is ample:* settled (`iter_ample`).

**Are these the usual iterated ultrapowers of L_δ[V]?** Yes. This is now proved in Lean, in `../successor-step/NOTE.md`. An earlier version of this section stated the target too weakly (audit 27): it asked only for an isomorphism at each successor step. Then nothing makes the isomorphisms fit together at limits. The correct statement, for M_α = the iterate along α:

> 1. M_0 is (L_δ[V], ∈, V).
> 2. There is an isomorphism of M_{α+1} with the ultrapower of M_α by its own predicate that keeps membership and the predicate and carries the map M_α → M_{α+1} given by α ⊂ α+1 to the map x ↦ class of the constant function x. It carries the new point to the class of the identity. The functions are the elements of M_α that are, inside M_α, functions whose domain is the image of κ. Two of them are identified if the element {x : f(x) = g(x)} of M_α has the predicate.
> 3. For a limit α, also for α = θ, M_α is the direct limit of the earlier M_β with the maps given by the inclusions.

Łoś's theorem is proved there for bounded formulas of the language with the predicate, not for all formulas.

## 5. Well-founded iterates from less than countable completeness [Lean, `Wf`]

- **`siter_wf_of_countable`:** the iterate along I is well-founded if the iterates along all countable parts of I are.
- **`set_iterate_of_countable`:** `set_iterate` under this condition.
- `siter_wf_of_common`: countable completeness is enough.
- **`ofZ_iterate` (example):** for a normal measure W on all subsets of κ, every ample δ > κ and every θ as in `set_iterate`, all hypotheses hold for V = W.

The published form: an ω₁-good M-ultrafilter is α-good for every α (Gitman and Welch, Theorem 2.10, who attribute it to Gaifman); countable completeness is sufficient (the same paper, introduction, attributed to Kunen). There M is a weak κ-model and the iteration is step by step, so the two statements agree only through the lemma of section 4. That countable well-foundedness is strictly weaker than countable completeness for some V is not shown here.

## 6. Sources

- Read for this note: V. Gitman and P. D. Welch, *Ramsey-like cardinals II*, arXiv 1104.4448, in excerpts: the passages on iterability in the introduction and in section 2, with Theorem 2.10. Not the whole paper.
- Read for the earlier note: see there.
- Not read: Gaifman, Kunen, Dodd and Jensen, Kanamori, Jech.

## 7. Not checked

- Whether ampleness of δ can be weakened to a closed limit of closed ordinals.
