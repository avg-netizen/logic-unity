# Stage 3: the initial part from conditions on bounded formulas

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-bounded-los`. No existing module and not ROADMAP.md was changed.

**Status.** The theorem of Łoś and the theorem on initial parts are proved from conditions on bounded formulas only. An example shows that this is a real gain: there no structure `Long` exists. A hierarchy with one set for each step and one rule is given that computes its own coding of pairs and contains, between two closed levels, all definable subsets of the lower one. That the levels J_α[U] are of this form is stated exactly in section 5 and is not proved.

Modules, all with the prefix `RoadCrossRootMainCoitSig`: `Bounded`, `Short`, `Deriv`, `Ladder`, `Pair`, `Closure`, `Next`. Build `scratch/build-summary.log`, audit `scratch/AxS.lean`: 258 declarations, at most `propext`, `Classical.choice`, `Quot.sound`.

## 1. Wrong, empty or missing, first

- **J_α[U] is not reached.** `next_level` gives one half of the comparison for the new hierarchy: definable sets appear. The translation between it and the J-hierarchy is missing (section 5).
- **"Bounded" is no restriction on the rule.** `Obeys` evaluates φ in the structure below b, so its quantifiers are bounded by b in any case. "C is given by the rule φ" is a bounded statement at all pairs for every formula φ (`rule_bdd`). The restriction concerns only what is asked of the structure.
- **Σ₁ does not come for free.** One direction of Łoś holds (`sigma_down`). The other needs witnesses for the Σ₁ formula (`los_sigma`). The maps between the iterates respect Σ₁ formulas under another hypothesis (section 3).
- **The example is still simple.** Its hierarchy is that of repeated limits. All its sets are definable in the order; only the family of all of them is not. It is not an example with `pairRule`.
- **No structure `Short` that obeys `pairRule` is given.** For this rule the theorem on initial parts is conditional on such a structure.
  **Remark (audit 21):** over a normal measure on all subsets of Ω there is one, on every well-ordered A that begins with Ω [Lean, `pair_short` in `../audit-21/scratch/PairShort.lean`]. It uses all functions. Without large cardinals none is given.
- **Two closed levels can be far apart.** Between δ and δ' there are more sets than the definable subsets of δ. So `next_level` is an inclusion, not an equality as for J.

## 2. What is asked

`Short M A` has the data of `Long M A`: the order A that begins with Ω, functions Ωⁿ → A closed under substitution, the relation C.

| Condition | Use |
|---|---|
| f(s) < g(s) and C(f(s), g(s)) are relations of M | atoms |
| for a bounded φ and functions g₁,…,g_k: if φ(g(s),a) for some a < g_j(s), then a function h gives such an a | bounded quantifiers |

**Where largeness may occur.** φ may contain "the set b is large" at any place, for any variable b. Each quantifier of φ runs over the elements of A below a variable. So a formula may quantify over the large sets with a number below g_j(s), and never over all large sets. A variable without a bound does not occur. This is the difference to `Long`, which includes the union of all large sets (`predicate_union` in audit 20).

**What is not asked.** That "g(s) is large" is a relation of M follows from amenability of M (`Short.big`). That every bounded formula gives a relation follows from the two conditions (`Short.define`). So the full conditions of `Long` imply these (`Long.short`).

**Which conditions of `Measured` are used** (by reading the proofs): for Łoś composition, coordinates, the Boolean operations, substitution, f < g, decided sections and amenability. Pressing down and the tails are used only for "large iff it contains a club".

**For an amenable J-structure** with the predicate U these conditions are what the proof of Łoś for Σ₀ formulas in Schindler and Zeman uses: the function that picks the least witness is in the structure, because the structure is closed under rudimentary functions and amenable. So the conditions should hold there [hand, not checked in the coding by ordinals]. For a weakly amenable measure over a model of ZFC⁻ in the sense of Gitman and Welch (U ∩ A is in the model for A of size κ) this needs that the sets with a number below g_j(s) form families of size κ; it is enough that every set of the model has size at most κ [hand].

## 3. Łoś, maps, initial part [Lean]

| Theorem | Statement | Hypotheses |
|---|---|---|
| `Short.los` | Łoś for bounded formulas | `Short M A` |
| `Short.iter_obeys` | every rule passes to the iterate | the structure obeys it |
| `Short.ext_bounded` | the maps between the iterates respect bounded formulas in both directions | strictly monotone map of index orders |
| `Short.ext_sigma` | they respect Σ₁ formulas in both directions | also `Tight`: functions bounded in A, constants present |
| `Short.iter_level` | the iterate along θ is a level of `hier φ (clubs θ)` | θ regular, uncountable, above the number of functions of M on Ω; iterate well-ordered; structure obeys φ |
| **`Short.initial_part`** | the shorter iterate embeds onto an initial part of the longer one, with the same places, sets and large sets | two structures with one rule φ, each as above |

`iter_obeys` does not use the maps. It goes from the structure to each iterate by Łoś, since the rule is a bounded statement at all pairs. For the maps the same follows from `ext_bounded` in the direction from the longer to the shorter iterate.

`Tight` corresponds to the statement that the Σ₀ ultrapower map is cofinal (Claim 6 there).

## 4. The example [Lean]

θ is regular and uncountable, M the order structure on θ, m ≤ ω. A is θ + m. The rule `derRule`: a set consists of the limits that are limits of every earlier large set. Over the clubs of θ the set with the number θ + j consists of the nonzero multiples of ω^(j+1) (`H_high`), and all of these are large.

- `ladder`: with functions that take finitely many of the new values this is a structure `Short`, and it obeys the rule (`ladder_obeys`). For m = ω it is `Tight`.
- **`ladder_not_long`:** for m = ω no structure `Long` over M has these sets, with any choice of functions. "x is in all large sets" says that x is a multiple of ω^ω, and this set is not a relation of M (`omega_not_rel`).
- `ladder_initial`: for m < m' ≤ ω and two cardinals θ, θ' the iterate of θ + m along κ is a proper initial part of that of θ' + m'. The order types are κ + m and κ + m' (`ladder_type`).

## 5. The hierarchy with one rule

**Source.** R. Schindler, M. Zeman, *Fine structure* (draft of the handbook chapter, public copy on the second author's page). Read: section 1 up to Lemma 1.10, and in section 8 the statement and proof of Theorem 8.4. There: J_{α+ω}[A] is the rudimentary closure of J_α[A] ∪ {J_α[A]}; the S-hierarchy adds at each step the images under a fixed finite list of 16 functions; J_α = S_α at limits; Lemma 1.7: P(J_α) ∩ J_{α+ω} consists of the subsets of J_α definable over J_α with parameters. Jensen's paper was not read.

**The rule `pairRule` [Lean].** Pairs of ordinals are enumerated by the limits l > 0 in Gödel's order: g(l) is the first pair not enumerated before (`g`). After each limit l follow 14 steps:

| Number | Set |
|---|---|
| l | all ordinals below l |
| l+2, l+3 | the ordinals below the first and the second entry of g(l) |
| l+5 | X \ Y, where X and Y are the sets whose numbers are the entries of g(l) |
| l+6, l+7, l+8 | pairs x with x₁ < x₂; pairs with x₁ in the set x₂; numbers of large sets |
| l+9, l+10 | graphs of the first and second entry |
| l+11 to l+15 | composition, pairing of two relations, preimage, domain, section at a point |

The steps l+1 and l+4 are empty. The rule is one formula in order, membership and largeness. It reads g(p) for p < l from the earlier sets, so no coding is assumed (`good`).

| Theorem | Statement |
|---|---|
| `g_le`, `closed_card` | the entries of g(l) are at most l; every uncountable cardinal is closed, that is, enumerates all pairs of its elements |
| **`next_level`** | δ < δ' closed: every subset of δ definable over the level at δ, with order, membership, largeness and parameters below δ, is a set with a number b, δ ≤ b < δ' |
| `level_definable` | every set is definable over the level at its number, by the rule, without parameters |

These hold for every predicate N. `next_level` corresponds to one inclusion of Lemma 1.7.

**The exact statement that is missing.** Let U be a set of subsets of κ, T the hierarchy of `pairRule` with N = U, and δ > κ a limit of closed ordinals.
1. For b < δ the set T(b) is in J_δ[U], and b ↦ T(b) is Σ₁ over J_δ[U] uniformly.
2. Every set of ordinals in J_δ[U] that is bounded in δ is T(b) for some b < δ.

Point 1 should follow from recursion inside J_δ[U] as in Lemma 1.10. Point 2 needs a coding of the sets of J_α by well-founded relations on ordinals, and `next_level` for the relations. Both are [conj] here. If they hold, "J_δ[U] is of this form" means: the same sets of ordinals, for such δ. For other δ I claim nothing; the two hierarchies move at different speed.
