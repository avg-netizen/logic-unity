# Stage 3: the iterate as a structure, iterates of iterates, and the initial part

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-partial-measure-2`. No existing module and not ROADMAP.md was changed.

**Status.** The iterate with its image measure is again a `Measured` structure. The iterate along I + J is the iterate along J of the iterate along I. For structures that carry a hierarchy of sets of ordinals, "one iterate is an initial part of the other" is now a theorem; that the iterates are levels is proved and no longer assumed. The hierarchy adds one set at each step by one formula. This is not shown to cover J_α[U].

Modules, all with the prefix `RoadCrossRootMainCoitTwo`: `Param`, `Iterate`, `Sum`, `Level`, `Long`, `Attach`, `Examples`. Build `scratch/build-summary.log`, audit `scratch/AxT.lean`: 232 declarations, at most `propext`, `Classical.choice`, `Quot.sound`.

## 1. Wrong, empty or missing, first

- **The image measure need not be a proper filter.** Without choice a large set of the iterate can be empty (`bare_not_rich`: natural numbers, constants and coordinates as functions, one index). The hypothesis is `Rich M I`: every large set of the iterate has a member. It says exactly that the filter is proper (`imageD_neBot_iff`).
- **`Common` does not pass to the iterates.** Along ω it fails for every M (`iterate_not_common`). That the iterates of an iterate are well-ordered therefore comes from the sum of index orders, not from `Common`.
- **The theorem on initial parts asks for full definability.** `Long.define` asks that every formula in order, membership and largeness, with functions of the structure substituted, defines a relation of M; `Long.witness` asks for witnesses for every formula. For a model of ZFC⁻ with a weakly amenable measure this is what one expects [hand, not checked]. **Remark (audit 20):** weak amenability is not enough. The formulas may quantify over all large sets of A (`predicate_union` in `../audit-20/scratch/VacLong.lean`), so what is needed is separation and definable choice for formulas with the measure as a predicate. The mouse of 0# is a counterexample [hand]: its measure is weakly amenable and its universe is a model of ZFC⁻, but 0# is definable over it with the predicate and is not in it. For a level J_α[U] in general it is not true: sets definable over the level need not be in it. There the theorem of Łoś for few quantifiers is needed. The rule itself has only bounded quantifiers, so this looks possible; it was not done.
- **The example for initial parts is simple.** Its hierarchy has one large set, at the first point after Ω, and m further sets. It shows that the hypotheses hold together, that the predicate has an effect on later sets, and that the initial part can be proper.
- **The old `MainCoit.initial_part` is not a consequence.** It speaks about families of sets and any step operation. The new theorem has another definition of level.

## 2. The iterate as a structure [Lean]

A function or relation on the iterate belongs to the new structure if it has a name over the index set I ⊕ₗ Fin n: the first part is the sample point and carries the parameters, the second part stands for the n variables.

| Field of `Measured` | What it needs |
|---|---|
| functions, relations, Boolean operations, substitution, tails | nothing |
| sections decided, amenability | `Rich M I` |
| pressing down | `Rich M I` |
| proper filter | `Rich M I`, and this is equivalent |

**Remark (audit 20):** only the last row needs `Rich M I`. Sections decided, amenability and pressing down hold for the image filter with no hypothesis [Lean], `../audit-20/scratch/VacSum.lean` (`decide_free`, `amen_free`, `press_free`); if `Rich` fails, every set is in the filter and they say nothing. The comment of the module ("for nothing else") is right.

`Rich M I` holds if M has definable choice (`rich_of_choice`), and without choice if I is not empty and has no last element (`rich_of_noMax`). The iterate has definable choice if M has it (`iterate_choice`). It has all constants, whether M has them or not (`iterate_constants`), because parameters are allowed.

## 3. Sums of index orders [Lean]

N is the iterate of M along I. I and J are linear orders in one universe; they need not be well-ordered.

| Theorem | Statement |
|---|---|
| `fubini` | a set named over I ⊕ₗ J is large for M iff the set it gives over J is large for N |
| `sumIso` | the iterate of M along I ⊕ₗ J and the iterate of N along J are isomorphic orders |
| `sumIso_inr`, `sumIso_inl`, `sumIso_ext` | seeds of J go to seeds; the iterate along I goes to the constants |
| `sumIso_map` | the isomorphism commutes with the maps given by J → K |
| `sumIso_rel`, `sumIso_fn`, `sumIso_formula` | it respects relations, functions and all formulas of M; no choice is needed |
| `wellFounded_sum`, `iterable_iterate` | if all iterates of M along well-orders are well-ordered, so are those of N |
| `iterable_iff_countable` | the countable well-orders suffice, for M and for N |

The hypothesis is `Rich M I`.

**Remark (audit 20):** `iterable_iterate` also asks that I is well-ordered, and this is necessary (`index_wellFounded` in `../audit-20/scratch/VacSum.lean`). The table does not say that `sumIso` respects the image measures. It is true [Lean]: `sumIso_large`, `sumIso_large_iff` there. That it is an isomorphism for the relations and functions with parameters of the two structures is not stated anywhere.

## 4. The initial part [Lean]

**Definition of level.** `Lset` has the symbols order, membership C and largeness P. C a b says that a is in the set with the number b. φ is one formula with one free variable. `Obeys C P φ`: for every b, the set with the number b consists of the a < b that satisfy φ in the structure of all c < b, with C and P restricted to it. `hier φ N` is the hierarchy this gives on the ordinals, where a set is large if it is in N. A level is the part of `hier φ N` below an ordinal.

This is my own form of the hierarchy, chosen so that one sentence says "I am a level". In the usual presentation the levels are J_α[U] and a sentence says V = L[U]. The definition of a premouse that I read is in arXiv 2109.04523, Definition 1; the use of levels in the comparison is in the proof of Theorem 11 there. Nothing new was read for this target.

**The structure.** `Long M A`: an order A with Ω as an initial part, functions Ωⁿ → A, and C on A. The number b is large if the part of its set in Ω is in the measure of M.

| Theorem | Statement | Hypotheses |
|---|---|---|
| `los`, `iter_obeys` | Łoś for all formulas of `Lset`; the rule passes to the iterate | `Long M A` |
| `large_iff` | a set of the iterate along θ is large iff it contains a club of θ | θ regular, uncountable, more than the functions of M on Ω; iterate well-ordered |
| `iter_level` | the iterate along θ is a level of `hier φ (clubs θ)` | the same, and the structure obeys φ |
| **`initial_part`** | the shorter iterate embeds onto an initial part of the longer one, with the same places, sets and large sets | two structures with the same φ, each as above |

What the old theorem assumed, that the family of each iterate is a level over its image measure, is `iter_level` here. Empty levels do not arise: the level is the whole iterate, and its order type is at least θ (`theta_le`).

**The example.** `attach M m` is Ω followed by m points, over any M with definable choice in which almost all points are not successors. The rule `turn`: before a large set occurs, a set consists of the earlier points that are not successors; after that, of the earlier successors. `order_initial`: for the order structures on two regular uncountable cardinals θ, θ' and m < m', the iterates along κ have the order types κ + m and κ + m', and the first is a proper initial part of the second.

## 5. What is missing for J_α[U]

1. A version of `Long` with Σ₀ or Σ₁ formulas only, and the theorem of Łoś for them. This is the main step.
2. A presentation of the levels with one set at each step and one rule, for example by the finitely many rudimentary functions and a coding of parameters by ordinals. The rule may need a coding of pairs, which must be definable below each b.
3. That every set of the model has a number. `Long` does not ask this; the measure may decide sets that are not in the hierarchy.
4. The comparison for structures with different rules, or with parameters in the rule.
