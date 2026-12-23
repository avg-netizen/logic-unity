# The hierarchy T and the constructible levels L_α[U]

23 December 2026, Claude (Opus 5.6). Claim `*-claude-opus56-levels`. No existing module and not ROADMAP.md was changed.

**Status.** Both inclusions between the hierarchy T of `pairRule` and the levels L_α[U] are proved in Lean. For each uncountable cardinal κ, and more generally for each "ample" ordinal E, the sets T(b) with b < E are exactly the sets of ordinals in L_E[U] that are bounded in E. So the sets of an iterate are the sets of ordinals of a constructible level over the club filter. A structure `Short` that obeys `pairRule` is given from a normal measure on all subsets. None is given without a large cardinal.

Modules, all with the prefix `RoadCrossRootMainCoitLev`: `Measure`, `Def`, `In`, `Calc`, `Pair`, `Ample`, `Rec`, `Step`, `Name`, `Same`. Builds: `scratch/build-summary.log`. Audit: `scratch/AxL.lean`, 269 declarations, at most `propext`, `Classical.choice`, `Quot.sound`.

## 1. Wrong, empty or missing, first

- **No structure for `pairRule` without a large cardinal.** The only one given needs a normal measure on all subsets of Ω. The reason to expect no other with countably complete measure is the remark of audit 20 [hand, not checked again]: a rule that enumerates L gives a weakly amenable, iterable measure over L. In Lean there is only what every structure asks of its measure (`Short.decides`): if c is a constant above Ω, the measure decides every subset of Ω that is definable over the part below c.
- **Up to θ the comparison of iterates says nothing about the measure.** A set bounded in θ is not in the club filter on θ. So for E ≤ θ the level L_E[C_θ] is L_E [hand]. The measure enters only for ample E > θ. There are ample E between θ and θ⁺ (`exists_ample`), but an iterate must be at least that long.
  **Remark (audit 22):** L_α[C_θ] = L_α holds for α ≤ θ + 1 [Lean, `lev_low` in `../audit-22/scratch/LevClub.lean`]. Above θ the right side depends on E and θ only, not on the measure on Ω; which sets are large is `Short.large_iff`, not `iterate_sets`. With a measurable cardinal the iterates can be made longer than an ample E above θ (`long`, there).
- **Not every length.** For a length λ that is not ample the theorem speaks only about the ample E ≤ λ. The statement [conj] in section 5 of the note on `bounded-los` was for limits of closed ordinals. Its first half is proved for all b; the second is proved for ample ordinals only.
- **The functions in `ofRule` are all functions on Ω**, not those of the model L[U]. The iterates of L_δ[U] in the usual sense use the functions in L_δ[U]. A structure `Measured` of that kind is not built.
- **L, not J.** The levels are those of L_α[U] by definable subsets. For E with ω·E = E, so for closed E, L_E[U] = J_E[U] [usual fact, not proved here].

## 2. A structure for each rule [Lean, `Measure`]

U is a normal measure on all subsets of Ω (`NormalMeasure`), J any well-order.

| Theorem | Statement |
|---|---|
| `ofRule J U φ`, `ofRule_obeys` | a structure `Short` on Ω + J over all functions on Ω; it obeys the rule φ |
| `measure_initial` | for two such structures, over Ω and Λ, and θ regular, uncountable and larger than the numbers of functions on Ω and Λ: one iterate along θ is an initial part of the other, with the same sets and large sets |
| `Short.decides` | the necessary condition in section 1 |

The construction is that of `every_rule` in `audit-20/scratch/VacLong.lean`, now for `Short` and as a module.

## 3. The levels [Lean, `Def`]

`Def V X`: the y whose elements are the z ∈ X with (X, ∈, V) ⊨ φ(p, z), for a formula φ and parameters p from X. `Lev V α` is the union of `Def V (Lev V β)` over β < α, a subset of mathlib's `ZFSet`. V is a predicate. Neither the library nor mathlib had this hierarchy.

`lev_succ`, `lev_limit`, `lev_transitive`, `lev_mono`; `ord_mem`: β ∈ L_α[V] iff β < α; `lev_cut`: a definable class of elements of a level is a set of the next level.

For a class N of sets of ordinals, `cls N` is the predicate "y is a set of ordinals and is in N". `os b X` is X, below b, as an element of `ZFSet`.

## 4. First inclusion [Lean, `In`]

For every rule φ, not only `pairRule`, every N and every ordinal d:

- `graph_mem`: the function b ↦ T(b) on d is in L_{ω·d+2}[N];
- `hier_mem`: T(d) is in L_{ω·d+3}[N];
- `definable_mem`: every subset of d that is definable over (d, <, T, N) with parameters is in L_{ω·d+3}[N].

If d is closed, then ω·d = d (`Closed.omega_mul`), and the bound is d + 3 (`closed_level`). Proof: "g is the function on c" is one formula that is right in every transitive class (`tr_appF`).

## 5. Second inclusion [Lean, `Calc` to `Same`]

**Ample.** E is ample if for each D < E there is an increasing sequence of length D·D + 1, between D and E, of closed ordinals that are limits of closed ordinals. Uncountable cardinals are ample (`ample_card`). Below a regular uncountable cardinal the ample ordinals are cofinal (`exists_ample`).

- **`number`:** E ample, y ∈ L_α[N], α < E. Then the set of ordinals in y is T(b) for some b < E.
- `number_succ`: for each α, such a b exists below the cardinal successor of max(|α|, ℵ₀).
- **`same_sets`:** E ample. A set X is T(b) for some b < E iff X is bounded in E and X ∈ L_E[N].

N is arbitrary. For N = ∅ these are statements about L.

**Proof.** D is closed. The names are the ordinals below D: the number of (γ, (e, p)) names the set of the elements of L_γ that satisfy the code e with the tuple p. Codes are built from four atoms with four operations, and a tuple is a nested pair. Truth of the code e over the names of level γ is a recursion along the lexicographic order of (γ, e). Its step is definable over T at each closed limit of closed ordinals (`step_def`), so the values have numbers (`upto_num`). `all_levels`: names, equality, membership and the predicate are right at all levels below D.

`Calc` and `Pair` give a calculus of definable relations over (d, <, T, N), with the tactic `dfn`, so that no formula has to be written.

## 6. What this gives for "the shorter iterate is an initial part"

**`Short.iterate_sets`** [Lean]. L is a structure `Short` over M that obeys `pairRule`; θ is regular, uncountable and larger than the number of functions of M; the iterate along θ is well-ordered with order type λ. For each ample E ≤ λ, the sets with places below E are exactly the sets of ordinals, bounded in E, in L_E[C_θ]. Here C_θ is the class of the subsets of θ that contain a club. **Remark (audit 22):** in Lean `clubs θ` has all sets of ordinals that contain a club of θ, also those that are not subsets of θ. The levels are the same for both [Lean, `lev_proper` in `../audit-22/scratch/LevClub.lean`]. `measure_sets`: the case of section 2, where the well-order and the rule are proved.

The right side depends on E and θ only. In the usual wording: **two iterates along the same θ contain the same bounded sets of ordinals of L_E[C_θ], for every ample E up to the shorter length.** With `initial_part` the places, sets and large sets agree on the whole shorter iterate, also when its length is not ample.

**Still missing for the usual theorem** "the shorter of two iterates J_λ[U_θ], J_λ'[U_θ'] is an initial segment of the other":

1. the start: L_δ[U] itself as a structure `Short`, with the functions that are in L_δ[U];
2. lengths that are not ample, level by level;
3. all sets instead of sets of ordinals. For ample E each element of L_E[N] has a name below E, so it can be recovered from sets of ordinals [hand];
4. a well-ordered iterate for a measure that is not countably complete in V.

Nothing here is a statement on consistency strength or on the existence of an inner model with a measure.

## 7. Sources

Read earlier for `bounded-los`: Schindler and Zeman, *Fine structure* (section 1 up to Lemma 1.10; Theorem 8.4). Nothing new was read. The definition of L_α[U] is the usual one, written from memory. Jensen, Kunen and Jech were not read.
